"""
Automatización VUR - Consulta de gravámenes por valorización.

El aplicativo usa Chrome (Selenium) solo para que el usuario inicie sesión en
VUR. Las consultas se hacen a los mismos servicios JSON que usa la página de
VUR, dentro de esa sesión:
    webresources/consultaIndices/datosBasicos/tierras/<círculo>-<número>
    webresources/consultaIndices/estadoJuridico/tierras/<círculo>-<número>
Así no se depende de leer tablas en pantalla.

Flujo por matrícula:
  1. Datos básicos: propietarios (todos), dirección, referencia catastral,
     municipio, Nupre, fecha de apertura del folio y matrículas matriz.
  2. Clasificación del municipio con la hoja "Proy x Mpio" del Excel de
     proyectos (incorporada al final de este archivo, sección DATOS DE PROYECTOS):
       000 / NO APLICA  -> no se consulta estado jurídico.
       001 / CONDONADA  -> se consulta estado jurídico.
       Sin clasificar   -> se consulta estado jurídico por precaución.
  3. Estado jurídico: se analizan las anotaciones. Es de valorización la que
     tiene alguna PALABRAS_VALORIZACION en su especificación. Una anotación
     posterior con "Se cancela anotación No: N" la marca como cancelada.
  4. Si no hay anotación de valorización y el folio se abrió DESPUÉS de la
     fecha límite del municipio (proyecto más antiguo), se revisan sus
     matrículas matriz como consultas nuevas, nivel por nivel y sin tope de
     niveles, hasta encontrar la valorización (y a quién se impuso) o llegar a
     folios sin matriz o anteriores a la fecha límite.

Todo el aplicativo está en ESTE archivo: código, datos de proyectos por
municipio, logo, icono, tipografía Poppins y pruebas automáticas. El logo, el
icono y las fuentes se recrean solos en %LOCALAPPDATA%\\VUR_Valorizacion\\recursos.

Uso:
  pythonw vur_valorizacion.py              abre el aplicativo
  python  vur_valorizacion.py --probar     ejecuta las pruebas automáticas
  python  vur_valorizacion.py --recursos   recrea logo, icono y fuentes
Instalación: Instalar_VUR.bat (descarga el ZIP del repositorio y ejecútelo).
Datos de proyectos: se regeneran con desarrollo/generar_datos_valorizacion.py.

Requisitos:
  pip install --user selenium pandas openpyxl xlrd
  (Selenium >= 4.6 gestiona ChromeDriver automáticamente.)
"""

import html
import json
import math
import os
import queue
import re
import threading
import tkinter as tk
import unicodedata
from collections import deque
from datetime import date, datetime
from pathlib import Path
from tkinter import filedialog, messagebox, simpledialog, ttk

import pandas as pd
from selenium import webdriver
from selenium.common.exceptions import (
    InvalidSessionIdException,
    JavascriptException,
    NoAlertPresentException,
    NoSuchWindowException,
    TimeoutException,
    WebDriverException,
)

# ---------------------------------------------------------------------------
# Configuración
# ---------------------------------------------------------------------------

URL_INICIO = "https://www.vur.gov.co/portal/pages/vur/inicio.jsf"
URL_API = "https://www.vur.gov.co/portal/PantallasVUR/webresources/consultaIndices/"
TIPO_CONSULTA = "tierras"  # el mismo que usan los módulos "...Tierras" del menú de VUR

# Datos propios de cada usuario de Windows (no van en la carpeta de trabajo):
# perfil de Chrome del programa (sesión de VUR) y recursos (logo, icono, fuentes).
CARPETA_USUARIO = Path(os.environ.get("LOCALAPPDATA") or Path.home()) / "VUR_Valorizacion"
_PERFIL_ANTERIOR = Path(__file__).resolve().parent / "selenium_profile"  # ubicación de versiones previas
PERFIL_CHROME = (_PERFIL_ANTERIOR if _PERFIL_ANTERIOR.is_dir() and not (CARPETA_USUARIO / "perfil_chrome").is_dir()
                 else CARPETA_USUARIO / "perfil_chrome")

MAX_INTENTOS = 3
GUARDADO_PARCIAL_CADA = 10
TIMEOUT_API = 120  # segundos por consulta a VUR

# Palabras que identifican una anotación de valorización en su ESPECIFICACION.
# "GRAVAMEN" no se usa sola: también aparece en hipotecas ("NATURALEZA JURIDICA
# DEL ACTO: GRAVAMEN"), lo que producía falsos positivos.
PALABRAS_VALORIZACION = ["VALORIZA", "INVIAS"]

# Revisión de matrículas matriz.
# No hay tope de niveles: se sube hasta que el folio no tenga matriz o sea
# anterior a la fecha límite. MAX_FOLIOS_SEGURIDAD solo protege contra un
# recorrido descontrolado (cada folio son 2 consultas del cupo diario de VUR).
MAX_FOLIOS_SEGURIDAD = 300
# Un folio con muchísimas matrices (englobe de un loteo) obligaba a pedir los datos de
# cada una: el 27/10/2026 la 018-0063397 (folio 018-51493, más de 300 matrices) gastó
# unas 300 consultas del cupo y 5 minutos para terminar igual en "revisión incompleta".
# Por encima de este número no se suben una por una y se pide revisión manual.
MAX_MATRICES_POR_FOLIO = 100
# El tope de 40 dejó sin revisar el englobe 020-225598 (41 matrices) de la 020-0237753, cuya
# valorización estaba en la matriz 020-0027629 (20/11/2026). Con 100, un englobe así cuesta
# unas 2 consultas por matriz; por encima se pide revisión manual y se listan las matrices.
# Margen de la fecha límite. Un proyecto distribuye la contribución sobre los predios como
# figuran en catastro, que se actualiza por ciclos de varios años (la Ley 14 de 1983 fija
# periodos de 5 años); así, un lote segregado poco antes del proyecto puede seguir en catastro
# como parte de su mayor extensión, y el gravamen se inscribe en el folio de la matriz.
# Caso real (18/11/2026): 018-0043686 (Peñol), abierto el 14/04/1989, siete semanas antes de la
# resolución 49 del 06/06/1989; la funcionaria halló la valorización en la mayor extensión
# 018-0002225 y el programa no subía por la regla de la fecha. Por eso solo se deja de subir
# cuando el folio se abrió más de MARGEN_CATASTRO_ANIOS años antes de la fecha límite.
MARGEN_CATASTRO_ANIOS = 10
# Si la revisión no se puede completar (tope de seguridad o una matriz sin
# respuesta), el estado queda "REVISION INCOMPLETA". Antes era "NO GRAVADA - REVISION
# INCOMPLETA" y se leía como "no gravada" (020-0237753, 20/11/2026: la valorización estaba en
# una matriz sin revisar).
ESTADO_INCOMPLETO = "REVISION INCOMPLETA"
# Si el folio de la matrícula consultada no está ACTIVO en VUR (p. ej. CERRADO), no se
# genera paz y salvo: no se consulta el estado jurídico ni las matrices (ahorra tiempo y
# cupo). Solo aplica a la matrícula consultada: las matrices suelen estar cerradas porque
# de ellas nacieron otros folios, y esas sí se revisan.
ESTADO_FOLIO_NO_ACTIVO = "FOLIO NO ACTIVO"
# Folio trasladado a otro círculo registral (VUR: estado del folio "TRASLADADO"). Caso 018-0013188
# (Carmen de Viboral, 01/12/2026): siempre se marca para revisión a fondo del funcionario.
ESTADO_TRASLADO = "TRASLADO"
# Fecha límite del municipio: la más antigua de sus proyectos, tomando para cada
# proyecto la Fecha de Inicio (hoja Vencimiento) o, si no la tiene, la fecha de
# la resolución (hoja Proyectos Valorización) o el 1 de enero de su año.
# Si el folio se abrió después de esa fecha, se revisa su matriz.

# Orden de columnas del Excel de resultados.
COLUMNAS_SALIDA = [
    "Matricula_Original", "Matricula_Limpia",
    "Propietario", "Total_Propietarios", "Tipo_Identificacion", "Numero_Identificacion",
    "Propietarios_Actuales", "Participacion_Propietarios",
    "Direccion_Inmueble", "Matricula_VUR", "Referencia_Catastral", "Departamento", "Municipio",
    "Nupre", "Tipo_Predio", "Estado_Folio", "Fecha_Apertura_Folio", "Matriculas_Matriz",
    "Clasificacion_Municipio", "Proyectos_Municipio", "Fecha_Limite_Revision",
    "Estado", "Ente_Valorizacion", "Confiabilidad", "Motivos_Revision", "Segunda_Pasada",
    "Matricula_Con_Anotacion", "Nivel_Matriz", "Detalle_Valorizacion", "Valorizacion_Folio_Cerrado",
    "Traslado_Circulo", "Resultado_Matricula_Actual", "Propietario_Gravado",
    "Matricula_Cancelacion", "Observaciones", "Afectaciones_Valorizacion", "Valorizacion_Otros_Entes",
    "Cadena_Revisada", "Folios_Revisados", "Notas_Proceso", "Intentos", "Fecha_Consulta", "Version_Aplicativo",
    "Fuente", "Funcionario", "Equipo",
]

# Orden del Excel de resultados (pedido de los profesionales, 27/10/2026): primero lo
# CONCLUYENTE (si tiene valorización, en qué folio se halló y si requiere revisión),
# luego lo que ellos usan; el resto queda AGRUPADO y oculto (botón [+] encima de las
# columnas). No se elimina: lo usan el histórico, "Comparar" y la trazabilidad.
COLUMNAS_VISIBLES = [
    "Matricula_Original", "Resultado", "Confiabilidad", "Motivos_Revision", "Estado", "Traslado_Circulo",
    "Resultado_Matricula_Actual", "Ente_Valorizacion", "Matricula_Con_Anotacion", "Nivel_Matriz", "Matricula_Cancelacion", "Propietario_Gravado",
    "Propietarios_Actuales", "Participacion_Propietarios", "Municipio", "Direccion_Inmueble", "Tipo_Predio",
    "Propietario", "Tipo_Identificacion",
    "Numero_Identificacion",
    "Observaciones", "Afectaciones_Valorizacion", "Valorizacion_Otros_Entes", "Cadena_Revisada",
    "Folios_Revisados", "Intentos",
    "Fuente", "Fecha_Consulta",
]
COLUMNAS_EXCEL = COLUMNAS_VISIBLES + [c for c in COLUMNAS_SALIDA if c not in COLUMNAS_VISIBLES]

# Versión de las reglas de análisis. Se escribe en cada fila del Excel para saber
# con qué reglas se obtuvo cada resultado.
VERSION_APLICATIVO = "2026.12.1-1"
# Versión de las REGLAS de análisis. Se cambia solo cuando cambia cómo se clasifica una
# matrícula; así los resultados guardados en el histórico con reglas anteriores no se
# reutilizan y se vuelven a consultar. Los cambios de pantalla no la modifican.
VERSION_REGLAS = "2026.12.1-1"

# Confiabilidad de cada resultado:
#   ALTA    -> todo lo que sustenta el estado viene explícito en VUR.
#   REVISAR -> algún dato se dedujo, faltó información o hay una alerta; los
#              motivos quedan en Motivos_Revision. Debe verlo un profesional.
# Segunda pasada: al terminar el lote, las matrículas cuyo resultado pudo deberse a
# una falla momentánea de VUR se consultan de nuevo tras una pausa. No se repiten
# las marcadas REVISAR por el contenido (propietario deducido, afectación...),
# porque consultar otra vez daría lo mismo.
ESPERA_SEGUNDA_PASADA = 60  # segundos de pausa antes de la segunda pasada


def necesita_segunda_pasada(reg):
    """True si el resultado pudo deberse a una respuesta fallida o vacía de VUR."""
    if reg.get("Estado") in ("SIN DATOS EN VUR", "ERROR"):
        return "Formato de matrícula inválido" not in (reg.get("Notas_Proceso") or "")
    if reg.get("Estado") == ESTADO_INCOMPLETO:
        notas = reg.get("Notas_Proceso") or ""
        return "no devolvió" in notas or "no se pudo revisar" in notas
    return "no devolvió el estado jurídico" in (reg.get("Notas_Proceso") or "")


CONFIABILIDAD_ALTA = "ALTA"
CONFIABILIDAD_REVISAR = "REVISAR"

# ---------------------------------------------------------------------------
# Datos de valorización por municipio (hoja "Proy x Mpio")
# ---------------------------------------------------------------------------

# Los datos (FUENTE_DATOS y MUNICIPIOS_VALORIZACION) están al final del archivo.

# Nombre como lo escribe VUR -> nombre en la hoja "Proy x Mpio".
ALIAS_MUNICIPIOS = {
    "SAN ANDRES DE CUERQUIA": "SAN ANDRES DE C.",
    "SAN JOSE DE LA MONTAÑA": "SAN JOSE DE LA M.",
    "SAN PEDRO DE LOS MILAGROS": "SAN PEDRO DE LOS M.",
    "SANTA FE DE ANTIOQUIA": "SANTA FE DE ANT",
    "SANTA ROSA DE OSOS": "SANTA ROSA",
    "DONMATIAS": "DON MATIAS",
    "EL CARMEN DE VIBORAL": "CARMEN DE VIBORAL",
    "EL SANTUARIO": "SANTUARIO",
    "EL RETIRO": "RETIRO",
    "EL PEÑOL": "PEÑOL",
    "CAROLINA DEL PRINCIPE": "CAROLINA",
    "SAN VICENTE FERRER": "SAN VICENTE",
}

ETIQUETAS_ESTADO_MUNICIPIO = {
    "000": "000 - NO GRAVADO",
    "001": "001 - BUSCAR SI TIENE GRAVAMEN",
    "NO_APLICA": "NO APLICA",
    "CONDONADA": "CONDONADA",
}

# Estados en los que NO se consulta el estado jurídico. MEDELLÍN figura como
# "NO APLICA" en la hoja; ARBOLETES (CONDONADA) sí se consulta para dejar
# constancia de la anotación y de su cancelación.
ESTADOS_SIN_CONSULTA = {"000", "NO_APLICA"}

# ---------------------------------------------------------------------------
# Utilidades puras
# ---------------------------------------------------------------------------


def normalizar(texto):
    """Mayúsculas, sin tildes ni diéresis, espacios colapsados."""
    if texto is None:
        return ""
    t = unicodedata.normalize("NFD", str(texto))
    t = "".join(c for c in t if unicodedata.category(c) != "Mn")
    return re.sub(r"\s+", " ", t).strip().upper()


def clave_municipio(texto):
    """Clave de comparación: normalizado, sin código numérico inicial ni punto final."""
    # VUR envía la Ñ dañada ("PE\ufffdOL"); es la única letra no ASCII de los municipios
    # que llega así, por lo que se reemplaza por N (igual que la Ñ normalizada).
    t = re.sub(r"^[\d\s\-]+", "", normalizar(str(texto or "").replace("\ufffd", "N")))
    return t.rstrip(".").strip()


def _construir_clasificacion():
    clasificacion = {clave_municipio(n): info for n, info in MUNICIPIOS_VALORIZACION.items()}
    for alias, nombre in ALIAS_MUNICIPIOS.items():
        destino = clave_municipio(nombre)
        if destino not in clasificacion:
            raise ValueError(f"Alias apunta a municipio inexistente: {nombre}")
        clasificacion[clave_municipio(alias)] = clasificacion[destino]
    return clasificacion


_CLASIFICACION_MUNICIPIOS = None


def clasificar_municipio(municipio):
    """Devuelve (estado, etiqueta, info) o (None, '', None) si no está en la hoja."""
    global _CLASIFICACION_MUNICIPIOS
    if _CLASIFICACION_MUNICIPIOS is None:  # se arma la primera vez (los datos están al final del archivo)
        _CLASIFICACION_MUNICIPIOS = _construir_clasificacion()
    info = _CLASIFICACION_MUNICIPIOS.get(clave_municipio(municipio))
    if not info:
        return None, "", None
    return info["estado"], ETIQUETAS_ESTADO_MUNICIPIO[info["estado"]], info


def describir_proyectos(info):
    """'008 URRAO - BETULIA (res. 1187, 1998, vence 2007-05-01)' separados por ' | '."""
    if not info:
        return ""
    partes = []
    for p in info.get("proyectos", []):
        detalle = [x for x in (
            f"res. {p['resolucion']}" if p.get("resolucion") else "",
            str(p["anio"]) if p.get("anio") else "",
            f"vence {p['fecha_vencimiento']}" if p.get("fecha_vencimiento") else "",
        ) if x]
        texto = f"{p.get('codigo') or ''} {p.get('obra', '')}".strip()
        partes.append(texto + (f" ({', '.join(detalle)})" if detalle else ""))
    return " | ".join(partes)


def parsear_fecha(texto):
    """Acepta dd/mm/aaaa, dd-mm-aaaa y aaaa-mm-dd. Devuelve date o None."""
    t = (texto or "").strip()
    for patron, orden in ((r"(\d{4})-(\d{1,2})-(\d{1,2})", "amd"), (r"(\d{1,2})[/-](\d{1,2})[/-](\d{4})", "dma")):
        m = re.search(patron, t)
        if m:
            a, b, c = (int(x) for x in m.groups())
            try:
                return date(c, b, a) if orden == "dma" else date(a, b, c)
            except ValueError:
                return None
    return None


def fecha_limite_municipio(info):
    """Fecha más antigua entre los proyectos del municipio (ver configuración)."""
    fechas = []
    for p in (info or {}).get("proyectos", []):
        f = parsear_fecha(p.get("fecha_inicio")) or parsear_fecha(p.get("fecha_resolucion"))
        if not f and p.get("anio"):
            f = date(int(p["anio"]), 1, 1)
        if f:
            fechas.append(f)
    return min(fechas) if fechas else None


def limpiar_matricula(valor):
    t = re.sub(r"^MI\s*", "", normalizar(valor))
    return t.replace(" ", "")


def sugerir_matricula(valor):
    """Para una matrícula con el círculo al final ('1554984001' o '1554984-001') propone
    '001-1554984'. Solo se sugiere: el programa nunca la corrige por su cuenta."""
    t = limpiar_matricula(valor)
    m = re.fullmatch(r"(\d{7})(\d{3})", t) or re.fullmatch(r"(\d{4,8})-(\d{2}[0-9N])", t)
    return f"{m.group(2)}-{m.group(1)}" if m else ""


def separar_matricula(matricula):
    """'01N-0005202' -> ('01N', '5202'). El servicio de VUR no acepta ceros a la izquierda."""
    m = re.fullmatch(r"([0-9A-Z]{3})-(\d+)", matricula or "")
    return (m.group(1), str(int(m.group(2)))) if m else None


def html_a_texto(valor):
    t = re.sub(r"<br\s*/?>", "\n", valor or "", flags=re.IGNORECASE)
    t = re.sub(r"<[^>]+>", " ", t)
    t = html.unescape(t).replace("\r", "\n")
    return "\n".join(re.sub(r"[ \t]+", " ", l).strip() for l in t.split("\n") if l.strip())


# VUR puede intercalar un aviso entre "ANOTACION:" y "Nro", p. ej.
# "ANOTACION: *** ESTA ANOTACION NO TIENE VALIDEZ *** Nro 4 Fecha: ..." (018-16830, revisión del 03/11/2026).
RE_ANOTACION = re.compile(r"ANOTACION:\s*(?:\*{3}[^*\n]*\*{3}\s*)?Nro\s*(\d+)\s*Fecha:\s*([\d/-]+)", re.IGNORECASE)
RE_CANCELA = re.compile(r"Se cancela anotaci\S*n No:\s*([\d,\s]+)", re.IGNORECASE)


def parsear_anotacion(valor_html):
    """Convierte una entrada de textoAnotaciones de VUR en un dict."""
    texto = html_a_texto(valor_html)
    m = RE_ANOTACION.search(texto)
    espec = re.search(r"ESPECIFICACION:\s*(.+)", texto)
    naturaleza = re.search(r"NATURALEZA JURIDICA DEL ACTO:\s*(.+)", texto)
    cancela = []
    for grupo in RE_CANCELA.findall(texto):
        cancela.extend(int(n) for n in re.findall(r"\d+", grupo))
    lineas = texto.split("\n")
    especificacion = espec.group(1).strip() if espec else ""
    if not especificacion and naturaleza:
        # Algunas anotaciones antiguas no traen ESPECIFICACION y solo dicen la naturaleza
        # del acto; se usa esa para clasificarlas y no dejar pasar una valorización.
        especificacion = naturaleza.group(1).strip()
    return {
        "nro": int(m.group(1)) if m else None,
        "fecha": m.group(2) if m else "",
        "especificacion": especificacion,
        "sin_especificacion": not espec,
        "sin_validez": "NO TIENE VALIDEZ" in normalizar(texto),   # anulada en el registro: no cuenta
        "naturaleza": naturaleza.group(1).strip() if naturaleza else "",
        "cancela": cancela,
        "de": [l[3:].strip() for l in lineas if l.startswith("DE:")],
        "a": [l[2:].strip() for l in lineas if l.startswith("A:")],
        "texto": texto,
    }


# Códigos de especificación de VUR observados en gravámenes de valorización reales:
#   430 "GRAVAMEN POR CONTRIBUCION DE VALORIZACION" (tabla de códigos anterior)
#   0212 "VALORIZACION ..." (tabla actual)
# Una anotación que menciona valorización con otro código no se descarta: se
# cuenta como gravamen pero el resultado queda marcado para revisión.
CODIGOS_GRAVAMEN_VALORIZACION = {"430", "212"}


def _codigo(especificacion):
    m = re.match(r"\s*(\d{3,4})\b", especificacion or "")
    return m.group(1).lstrip("0") if m else ""


def es_cancelacion(anotacion):
    """Anotación que cancela otra: código 08xx, '(CANCELACION)' o 'Se cancela anotación No:'."""
    espec = normalizar(anotacion["especificacion"])
    return bool(anotacion["cancela"]) or "(CANCELACION)" in espec or bool(re.match(r"0?8\d\d\b", espec)) \
        or bool(re.match(r"(\d{3,4}\s+)?CANCELACION", espec))  # p. ej. "0723 CANCELACION VALORIZACION"


def _menciona_valorizacion(anotacion):
    espec = normalizar(anotacion["especificacion"])
    return any(normalizar(p) in espec for p in PALABRAS_VALORIZACION)


def _naturaleza_gravamen(anotacion):
    """True si VUR clasifica el acto como gravamen: '... (GRAVAMEN)' al final de la especificación
    o NATURALEZA JURIDICA DEL ACTO: GRAVAMEN."""
    espec = normalizar(anotacion["especificacion"])
    return bool(re.search(r"\(GRAVAMEN\)\s*$", espec)) or normalizar(anotacion.get("naturaleza", "")).startswith("GRAVAMEN")


def _menciona_afectacion(anotacion):
    texto = normalizar(anotacion["especificacion"] + " " + anotacion["naturaleza"])
    return "AFECTACION" in texto or "INENAJENAB" in texto or "MEDIDA CAUTELAR" in texto


def tipo_valorizacion(anotacion):
    """None si no tiene relación con valorización; si no: 'cancelacion', 'afectacion',
    'gravamen' (código conocido) o 'dudosa' (menciona valorización con código no reconocido)."""
    if not _menciona_valorizacion(anotacion):
        return None
    if es_cancelacion(anotacion):
        return "cancelacion"
    # Lo que VUR inscribe con código de gravamen (430/0212) o con naturaleza "(GRAVAMEN)" es un
    # gravamen aunque el texto diga "afectación" o "medida cautelar": p. ej. "430 AFECTACION POR
    # VALORIZACION MEDIDA CAUTELAR (GRAVAMEN)" en 025-5759 (fallo del 12/11/2026: se informaba
    # como afectación y la matrícula salía NO GRAVADA). La afectación informativa es la de
    # inenajenabilidad (código 380, naturaleza "medida cautelar").
    if _codigo(anotacion["especificacion"]) in CODIGOS_GRAVAMEN_VALORIZACION or _naturaleza_gravamen(anotacion):
        return "gravamen"
    if _menciona_afectacion(anotacion):
        return "afectacion"
    # 999 = "OTRO": código genérico de VUR para actos de la tabla antigua, p. ej.
    # "999 GRAVAMEN DE VALORIZACION (430) (OTRO)" (001-77175). Si el texto dice que es un
    # gravamen, es un gravamen normal (revisión del funcionario del 03/11/2026).
    if _codigo(anotacion["especificacion"]) == "999" and "GRAVAMEN" in normalizar(anotacion["especificacion"]):
        return "gravamen"
    return "dudosa"


def es_valorizacion(anotacion):
    """Gravamen por valorización (no sus cancelaciones ni las afectaciones de inenajenabilidad)."""
    return tipo_valorizacion(anotacion) in ("gravamen", "dudosa")


def _referencias(texto):
    """Números de obra/resolución citados ('OBRA 808', 'RESOLUCION 939') para vincular cancelaciones."""
    return set(re.findall(r"(?:OBRA|RESOLUCION|RES\.?|OFICIO)\s*(?:N[O°.]*\s*)?(\d{2,})", normalizar(texto)))


def analizar_folio(anotaciones):
    """Clasifica las anotaciones de un folio.

    Devuelve dict con:
      valorizacion: gravámenes por valorización (con 'cancelada_por' y 'vinculo':
                    'numero' si la cancelación cita su número, 'texto' si se dedujo).
      afectaciones: afectaciones de inenajenabilidad por valorización (no deciden el
                    estado; se informan al profesional), con 'cancelada_por'.
      cancelaciones: cancelaciones de los gravámenes, o de una valorización
                    inscrita en otro folio (la cita no existe en este folio).
      estado: 'GRAVADA', 'GRAVAMEN CANCELADO' o 'NO GRAVADA'.

    Algunas cancelaciones de VUR no traen "Se cancela anotación No:" (p. ej.
    01N-5052127, anotación 6 "CANCELACION ... DE VALORIZACION OBRA 808"). En
    ese caso se vinculan a las anotaciones vigentes anteriores del mismo tipo
    que citen la misma obra o resolución; si no comparten referencia, a todas
    las vigentes anteriores de ese tipo. El vínculo queda marcado 'texto'.
    """
    # Una anotación que VUR marca "NO TIENE VALIDEZ" no grava ni cancela; si menciona
    # valorización, describir_no_reconocidas pide revisarla.
    anotaciones = [a for a in anotaciones if not a.get("sin_validez")]
    valorizacion = [dict(a, cancelada_por=None, vinculo="") for a in anotaciones if es_valorizacion(a)]
    afectaciones = [dict(a, cancelada_por=None, vinculo="") for a in anotaciones
                    if tipo_valorizacion(a) == "afectacion"]
    por_nro = {a["nro"]: a for a in valorizacion + afectaciones}
    nros_folio = {a["nro"] for a in anotaciones}
    cancelaciones = []
    for a in anotaciones:
        if not es_cancelacion(a):
            continue
        objetivos = [n for n in a["cancela"] if n in por_nro]
        vinculo = "numero"
        if not objetivos and a["cancela"]:
            if _menciona_valorizacion(a) and not any(n in nros_folio for n in a["cancela"]):
                cancelaciones.append(a)  # cita una anotación de otro folio (gravamen en la matriz)
            continue
        if not objetivos and _menciona_valorizacion(a):
            grupo = afectaciones if _menciona_afectacion(a) else valorizacion
            previas = [x for x in grupo if x["cancelada_por"] is None and (x["nro"] or 0) < (a["nro"] or 10**9)]
            refs = _referencias(a["texto"])
            comunes = [x for x in previas if refs & _referencias(x["texto"])]
            objetivos = [x["nro"] for x in (comunes or previas)]
            vinculo = "texto"
            if not objetivos:
                if not _menciona_afectacion(a):
                    cancelaciones.append(a)  # cancela una valorización inscrita en otro folio
                continue
        if not objetivos:
            continue
        if any(por_nro[n] in valorizacion for n in objetivos):
            cancelaciones.append(a)
        for n in objetivos:
            por_nro[n]["cancelada_por"] = a["nro"]
            por_nro[n]["vinculo"] = vinculo
            por_nro[n]["cancelacion"] = a  # se informa junto a la afectación cancelada
    if not valorizacion:
        estado = "GRAVAMEN CANCELADO" if cancelaciones else "NO GRAVADA"
    elif any(a["cancelada_por"] is None for a in valorizacion):
        estado = "GRAVADA"
    else:
        estado = "GRAVAMEN CANCELADO"
    return {"valorizacion": valorizacion, "afectaciones": afectaciones,
            "cancelaciones": cancelaciones, "estado": estado}


# ---------------------------------------------------------------------------
# Ente que impuso la valorización
# ---------------------------------------------------------------------------
# Solo interesa a la Gobernación la valorización DEPARTAMENTAL. La MUNICIPAL (p. ej.
# 020-0036604, "MUNICIPIO DE RIONEGRO") se informa en la columna Valorizacion_Otros_Entes,
# pero no define el estado ni detiene la búsqueda en las matrices. La NACIONAL (INVIAS)
# SÍ compete a la Gobernación, aunque con otro tipo de paz y salvo (confirmado por el área
# el 30/10/2026): cuenta igual y el resultado dice "INVIAS". La de ente no reconocido se
# trata como departamental por precaución y se pide revisar. Palabras tomadas de las anotaciones reales del histórico (28/10/2026).
ENTE_DEPARTAMENTAL, ENTE_MUNICIPAL, ENTE_NACIONAL, ENTE_DESCONOCIDO = (
    "DEPARTAMENTAL", "MUNICIPAL", "NACIONAL", "SIN IDENTIFICAR")
_ENTES = (
    # "VALORIZACION MUNICIPAL" (p. ej. la de Medellín) va antes, porque su nombre antiguo también
    # era "Departamento Administrativo de Valorización Municipal".
    (ENTE_MUNICIPAL, re.compile(r"VALORIZACION MUNICIPAL")),
    # El "Departamento Administrativo de Valorización" (sin "municipal") era la entidad de
    # valorización de la Gobernación de Antioquia (025-5759, res. 1114 de 1997 = proyecto 005).
    (ENTE_DEPARTAMENTAL, re.compile(r"DEPARTAMENTO DE ANTIOQUIA|GOBERNACION|GOB\.? ?ANTIOQUIA|DEPARTAMENTAL|DEPTAL"
                                    r"|DEPTO\.? ?(ADMI|ADTIVO|ADMTIVO)|DEPARTAMENTO ADMINISTRATIVO DE VALORIZACION"
                                    r"|890\.?900\.?286")),
    (ENTE_MUNICIPAL, re.compile(r"MUNICIPIO|MUNICIPAL|ALCALDIA|\bMPL\b|IMPES")),
    (ENTE_NACIONAL, re.compile(r"INVIAS|INSTITUTO NACIONAL DE VIAS|NACION\b")),
)


def ente_valorizacion(anotacion):
    """Ente de una anotación: primero por quién la inscribe (DE:), luego por el documento y, si
    sigue sin identificarse, por la resolución: si coincide con un proyecto de la Gobernación en
    el municipio consultado, es departamental (queda anotado en 'ente_evidencia')."""
    doc = re.search(r"Doc:\s*(.*)", anotacion.get("texto", ""))
    for fuente in (" | ".join(anotacion.get("de") or []), doc.group(1) if doc else ""):
        texto = normalizar(fuente)
        for ente, patron in _ENTES:
            if texto and patron.search(texto):
                return ente
    proyecto = proyecto_por_resolucion(anotacion.get("municipio_consulta"), doc.group(1) if doc else "")
    if proyecto:
        anotacion["ente_evidencia"] = proyecto
        return ENTE_DEPARTAMENTAL
    return ENTE_DESCONOCIDO


def proyecto_por_resolucion(municipio, doc):
    """'005 PTE GABINO - ... (res. 1114 de 1997)' si el documento cita una resolución y año que
    coinciden con un proyecto de valorización de la Gobernación en ese municipio; si no, ''."""
    if not municipio or not doc:
        return ""
    m = re.search(r"RESOLUCION\s*(?:N[O°.]*\s*)?(\d{1,6})\D{0,12}?((?:19|20)\d\d)", normalizar(doc))
    if not m:
        return ""
    numero, anio = m.group(1).lstrip("0"), int(m.group(2))
    _, _, info = clasificar_municipio(municipio)
    for p in (info or {}).get("proyectos", []):
        anio_p = p.get("anio") or (parsear_fecha(p.get("fecha_resolucion")) or date(1, 1, 1)).year
        if str(p.get("resolucion") or "").lstrip("0") == numero and anio_p == anio:
            return f"{p.get('codigo') or ''} {p.get('obra', '')} (res. {numero} de {anio})".strip()
    return ""


def separar_por_ente(analisis):
    """Deja en el análisis solo lo departamental (o de ente desconocido) y aparte lo demás.

    Una cancelación sigue al gravamen que cancela; si cancela algo de otro folio, se juzga
    por su propio texto. El estado se recalcula con lo que queda.
    Devuelve (analisis_departamental, otras) con otras = [(anotación, ente)].
    """
    relevante = lambda a: ente_valorizacion(a) != ENTE_MUNICIPAL
    val = [a for a in analisis["valorizacion"] if relevante(a)]
    otras = [(a, ente_valorizacion(a)) for a in analisis["valorizacion"] if not relevante(a)]
    canceladas_por = {a["cancelada_por"] for a in analisis["valorizacion"] if a["cancelada_por"]}
    canc_relevantes = {a["cancelada_por"] for a in val if a["cancelada_por"]}
    cancelaciones = []
    for c in analisis["cancelaciones"]:
        if c["nro"] in canc_relevantes or (c["nro"] not in canceladas_por and relevante(c)):
            cancelaciones.append(c)
        else:
            otras.append((c, ente_valorizacion(c)))
    if not val:
        estado = "GRAVAMEN CANCELADO" if cancelaciones else "NO GRAVADA"
    elif any(a["cancelada_por"] is None for a in val):
        estado = "GRAVADA"
    else:
        estado = "GRAVAMEN CANCELADO"
    return dict(analisis, valorizacion=val, cancelaciones=cancelaciones, estado=estado), otras


def analizar_anotaciones(anotaciones):
    """Compatibilidad: (valorizacion, cancelaciones, estado)."""
    r = analizar_folio(anotaciones)
    return r["valorizacion"], r["cancelaciones"], r["estado"]


def describir_no_reconocidas(etiqueta, anotaciones):
    """Explica qué anotaciones no se pudieron leer y si podrían ocultar una valorización.

    Devuelve (motivos, notas). Las entradas vacías que a veces trae VUR se ignoran.
    """
    motivos, notas = [], []
    for i, a in enumerate(anotaciones, 1):
        if not a["texto"].strip():
            continue
        if a.get("sin_validez"):
            nombre = f"anotación {a['nro']}" if a["nro"] is not None else f"entrada {i}"
            if any(normalizar(p) in normalizar(a["texto"]) for p in PALABRAS_VALORIZACION):
                motivos.append(f"{etiqueta}: {nombre} marcada «NO TIENE VALIDEZ» y MENCIONA VALORIZACIÓN: "
                               "no se tuvo en cuenta; revisarla en VUR")
                notas.append(f"Texto de la {nombre} de {etiqueta}: «{a['texto'][:300]}»")
            else:
                notas.append(f"{etiqueta}: la {nombre} dice «NO TIENE VALIDEZ»; no se tuvo en cuenta")
            continue
        if a["nro"] is None:
            falla = f"entrada {i} sin número de anotación"
        elif not a["especificacion"]:
            falla = f"anotación {a['nro']} sin especificación ni naturaleza del acto"
        else:
            if a.get("sin_especificacion"):
                notas.append(f"{etiqueta}: la anotación {a['nro']} no trae ESPECIFICACION; "
                             "se clasificó por la naturaleza del acto")
            continue
        menciona = any(normalizar(p) in normalizar(a["texto"]) for p in PALABRAS_VALORIZACION)
        aviso = " y MENCIONA VALORIZACIÓN: revisarla en VUR" if menciona else ""
        motivos.append(f"{etiqueta}: {falla}{aviso}")
        notas.append(f"Texto de la {falla} de {etiqueta}: «{a['texto'][:300]}»")
    return motivos, notas


def es_adquisicion(anotacion):
    return "MODO DE ADQUISICION" in normalizar(anotacion["naturaleza"] + " " + anotacion["especificacion"])


def propietarios_en_fecha(anotaciones, nro_limite=None):
    """Personas 'A:' de la última anotación de adquisición (compraventa, adjudicación...)
    anterior a la anotación nro_limite (o la última del folio si no se indica).
    Devuelve (personas, nro_anotacion) o ([], None)."""
    candidatas = [a for a in anotaciones if es_adquisicion(a) and a["a"] and not a.get("sin_validez")
                  and (nro_limite is None or (a["nro"] or 0) < nro_limite)]
    if not candidatas:
        return [], None
    ultima = max(candidatas, key=lambda a: a["nro"] or 0)
    return ultima["a"], ultima["nro"]


def propietarios_hasta_fecha(anotaciones, fecha):
    """Personas 'A:' de la última adquisición inscrita en o antes de 'fecha'. ([], None) si no hay."""
    candidatas = []
    for a in anotaciones:
        f = parsear_fecha(a["fecha"])
        if es_adquisicion(a) and a["a"] and not a.get("sin_validez") and f and f <= fecha:
            candidatas.append((f, a["nro"] or 0, a))
    if not candidatas:
        return [], None
    ultima = max(candidatas, key=lambda x: x[:2])[2]
    return ultima["a"], ultima["nro"]


MAX_MATRICES_PROPIETARIO = 3  # en un englobe se miran como máximo las 3 primeras matrices


def propietario_desde_matrices(api, folio, db_folio, fecha_gravamen):
    """Deduce a quién se le impuso un gravamen que no nombra al propietario.

    Caso: el gravamen está en un folio sin compra anterior (p. ej. 01N-5052127 de
    Bello). Ese folio nació de su matriz, así que el dueño al abrirse es el dueño
    de la matriz en esa fecha. Se busca la última adquisición de la matriz hasta
    la apertura del folio (o hasta la fecha del gravamen si no hay apertura).

    Devuelve una lista de textos "PERSONA (dueño de la matriz X según anotación N)".
    Es siempre una deducción: el resultado debe quedar para revisión.
    """
    corte = parsear_fecha((db_folio or {}).get("fechaAperturaFolio")) or parsear_fecha(fecha_gravamen)
    if not corte:
        return []
    hallados = []
    for m in ((db_folio or {}).get("matriculasMatriz") or [])[:MAX_MATRICES_PROPIETARIO]:
        partes = separar_matricula(m)
        if not partes:
            continue
        ej = api.estado_juridico(*partes)
        anotaciones = [parsear_anotacion(t) for t in (ej or {}).get("textoAnotaciones") or []]
        personas, nro = propietarios_hasta_fecha(anotaciones, corte)
        hallados.extend(f"{limpiar_persona(p)} (dueño de la matriz {m} según su anotación {nro}, "
                        f"deducido)" for p in personas)
    return hallados


def limpiar_persona(texto):
    """'MONTOYA RAMIREZ JOSE   CC 123  X' -> 'MONTOYA RAMIREZ JOSE (CC 123) X'."""
    t = re.sub(r"\s+", " ", texto or "").strip()
    m = re.search(r"\b(CC|NIT|TI|CE|PA)\s*([\d.\-]+)", t)
    if m:
        nombre, resto = t[:m.start()].strip(), t[m.end():].strip()
        t = f"{nombre} ({m.group(1)} {m.group(2)})" + (f" {resto}" if resto else "")
    # En VUR, "X" al final indica titular del derecho real de dominio e "I", dominio incompleto.
    t = re.sub(r"\s+X$", " [titular]", t)
    return re.sub(r"\s+I$", " [dominio incompleto]", t)


def _tipo_documento(p):
    tipo = p.get("tipoDocumento")
    return (tipo.get("nombre") if isinstance(tipo, dict) else tipo) or ""


def formatear_propietarios(propietarios):
    """Lista JSON de VUR -> 'NOMBRE (CC 123) 50% [titular]; ...'."""
    partes = []
    for p in propietarios or []:
        nombre = re.sub(r"\s+", " ", p.get("nombre") or "").strip()
        ident = " ".join(x for x in (_tipo_documento(p), (p.get("numeroDocumento") or "").strip()) if x)
        texto = nombre + (f" ({ident})" if ident else "")
        pct = p.get("porcentajeParticipacion")
        if pct not in (None, ""):
            texto += f" {pct}" if str(pct).endswith("%") else f" {pct}%"
        if (p.get("titular") or "").strip().upper() == "X":
            texto += " [titular]"
        partes.append(texto)
    return "; ".join(partes)


ZONAS_CATASTRALES = {"00": "RURAL", "01": "URBANO"}  # 02 a 99: corregimientos / centros poblados


def zona_catastral(referencia):
    """Zona deducida de la referencia catastral (número predial de 20 o 30 dígitos del IGAC):
    dígitos 6-7 = zona (00 rural, 01 urbano, 02-99 corregimiento). '' si no se puede deducir."""
    t = re.sub(r"\D", "", referencia or "")
    if len(t) not in (20, 30):
        return ""
    zona = t[5:7]
    return ZONAS_CATASTRALES.get(zona, f"CORREGIMIENTO / CENTRO POBLADO (zona {zona})")


def tipo_predio(db):
    """Tipo de predio de VUR; si VUR no lo trae, la zona según la referencia catastral (marcada como deducida)."""
    tipo = (db.get("tipoPredio") or "").strip()
    if tipo and normalizar(tipo) not in ("SIN INFORMACION", "NO REGISTRA"):
        return tipo
    zona = zona_catastral(db.get("referenciaCatastral"))
    if zona:
        return f"{zona} (según la referencia catastral; VUR no lo indica)"
    return tipo


def extraer_campos(db):
    """Columnas de datos básicos a partir del JSON de VUR."""
    props = db.get("propietarios") or []
    primero = props[0] if props else {}
    return {
        "Propietario": re.sub(r"\s+", " ", primero.get("nombre") or "").strip(),
        "Total_Propietarios": len(props),
        "Tipo_Identificacion": _tipo_documento(primero),
        "Numero_Identificacion": (primero.get("numeroDocumento") or "").strip(),
        "Propietarios_Actuales": formatear_propietarios(props),
        "Direccion_Inmueble": re.sub(r"\s+", " ", db.get("direccion") or "").strip(),
        "Matricula_VUR": f"{db.get('circulo', '')}-{db.get('numeroMatricula', '')}",
        "Referencia_Catastral": db.get("referenciaCatastral") or "",
        "Departamento": (db.get("departamento") or {}).get("nombre", ""),
        "Municipio": ((db.get("municipio") or {}).get("nombre") or "").replace("\ufffd", "Ñ"),
        "Nupre": db.get("nupre") or "",
        "Tipo_Predio": tipo_predio(db),
        "Estado_Folio": db.get("estadoFolio") or "",
        "Fecha_Apertura_Folio": db.get("fechaAperturaFolio") or "",
        "Matriculas_Matriz": ", ".join(db.get("matriculasMatriz") or []),
    }


RE_PORCENTAJE = re.compile(r"(?<![\d.,'])(\d{1,3}(?:[.,]\d{1,4})?)\s*%")


def porcentaje_en_texto(texto):
    """'... -EL 40%' -> 40.0; '33,34 %' -> 33.34. None si no hay un porcentaje válido (0 < x <= 100)."""
    m = RE_PORCENTAJE.search(texto or "")
    if not m:
        return None
    valor = float(m.group(1).replace(",", "."))
    return valor if 0 < valor <= 100 else None


def _formato_pct(valor):
    return f"{valor:.2f}".rstrip("0").rstrip(".") + "%"


def participacion(propietarios):
    """Participación de cada propietario a partir de [(nombre, porcentaje o None)].

    - Si VUR trae el porcentaje (campo o texto del nombre), se usa: «(VUR)».
    - Si algunos lo traen y otros no, el resto hasta 100 % se reparte por igual entre los que no:
      «(deducido: resto hasta 100 %)».
    - Si ninguno lo trae y hay varios, se presumen partes iguales: «(presunto: partes iguales;
      VUR no indica %)». Es una presunción: el título de adquisición puede fijar otras cuotas.
    - Si los porcentajes de VUR no suman 100 %, se avisa."""
    props = [(n, p) for n, p in propietarios if n]
    if not props:
        return ""
    if len(props) == 1:
        nombre, pct = props[0]
        if not pct or abs(pct - 100) <= 0.1:
            return f"{nombre}: 100% (único propietario)"
        return (f"{nombre}: {_formato_pct(pct)} (VUR) · VUR solo lista a este propietario; el otro "
                f"{_formato_pct(100 - pct)} no aparece: verificar")
    conocidos = [p for _, p in props if p]
    faltan = [n for n, p in props if not p]
    partes = []
    if not conocidos:
        cuota = 100 / len(props)
        return (f"Presunto: partes iguales, {_formato_pct(cuota)} cada uno ({len(props)} propietarios; VUR no indica %"
                " — verificar en el título)")
    resto = 100 - sum(conocidos)
    for nombre, pct in props:
        if pct:
            partes.append(f"{nombre}: {_formato_pct(pct)} (VUR)")
        elif resto > 0.01:
            partes.append(f"{nombre}: {_formato_pct(resto / len(faltan))} (deducido: resto hasta 100%)")
        else:
            partes.append(f"{nombre}: sin % en VUR")
    texto = "; ".join(partes)
    total = sum(conocidos) + (resto if faltan and resto > 0.01 else 0)
    if abs(total - 100) > 0.1:
        texto += (f" · los porcentajes suman {_formato_pct(total)}: VUR no lista a todos los copropietarios o hay "
                  "cuotas sin registrar; verificar")
    return texto


def _nombre_corto(texto):
    """Nombre sin documento ni marca de titular, para la columna de participación."""
    t = limpiar_persona(texto)
    t = re.sub(r"\s*\((CC|NIT|TI|CE|PA|C[ÉE]DULA[^)]*|NIT[^)]*)[^)]*\)", "", t)
    t = re.sub(r"\s*\[(titular|dominio incompleto)\]", "", t)
    t = re.sub(r"[\s\-]*(?:\bEL\b|\bLA\b|\bDEL\b)?\s*" + RE_PORCENTAJE.pattern, "", t)   # "-EL 40%"
    t = re.sub(r"\bC\.\s*C\.?\s*[\d'.,]+\.?%?", "", t)    # "C.C. 32'327.124.%" escrito dentro del nombre
    t = re.sub(r"\(\s*\)", "", t)
    return re.sub(r"[\s\-]+$", "", re.sub(r"\s+", " ", t)).strip(" -")


def completar_datos_predio(registro, api, circulo, numero):
    """Completa lo que VUR no trae en los datos básicos, para TODAS las matrículas (gravadas o no):
    propietarios actuales (desde el estado jurídico), participación (%) y dirección (desde la
    matriz, marcada). Lo deducido queda señalado en el propio texto y en Notas_Proceso."""
    notas = []
    db = api.datos_basicos(circulo, numero) or {}
    props = db.get("propietarios") or []
    if props:
        lista = [(_nombre_corto(p.get("nombre") or ""), _pct_propietario(p)) for p in props]
    else:
        lista = []
        ej = api.estado_juridico(circulo, numero)   # en caché si ya se consultó; si no, 1 consulta
        anotaciones = [parsear_anotacion(t) for t in (ej or {}).get("textoAnotaciones") or []]
        personas, nro_adq = propietarios_en_fecha(anotaciones)
        if personas and not registro.get("Propietarios_Actuales"):
            registro["Propietarios_Actuales"] = "; ".join(limpiar_persona(x) for x in personas) + \
                f" (según anotación {nro_adq} del estado jurídico; datos básicos no trae propietarios)"
            registro["Propietario"] = limpiar_persona(personas[0])
            registro["Total_Propietarios"] = len(personas)
            notas.append("Propietarios actuales tomados del estado jurídico (datos básicos no los trae)")
        lista = [(_nombre_corto(x), porcentaje_en_texto(x)) for x in personas]
        if not personas and not registro.get("Propietarios_Actuales"):
            registro["Propietarios_Actuales"] = "Sin propietarios en VUR (ni en datos básicos ni en el estado jurídico)"
    registro["Participacion_Propietarios"] = participacion(lista)

    if not (registro.get("Direccion_Inmueble") or "").strip():
        matrices = db.get("matriculasMatriz") or []
        texto = "SIN DIRECCIÓN EN VUR"
        if matrices:
            partes = separar_matricula(matrices[0])
            db_matriz = api.datos_basicos(*partes) if partes else None   # en caché si ya se subió por la matriz
            direccion = re.sub(r"\s+", " ", (db_matriz or {}).get("direccion") or "").strip()
            if direccion:
                texto += f" · la matriz {matrices[0]} registra: {direccion}"
                notas.append(f"Dirección: VUR no la trae para este folio; se muestra la de la matriz {matrices[0]}")
        registro["Direccion_Inmueble"] = texto
    if notas:
        registro["Notas_Proceso"] = "; ".join(x for x in [registro.get("Notas_Proceso") or ""] + notas if x)
    return registro


def _pct_propietario(p):
    pct = p.get("porcentajeParticipacion")
    if pct not in (None, ""):
        try:
            valor = float(str(pct).replace("%", "").replace(",", ".").strip())
            if 0 < valor <= 100:
                return valor
        except ValueError:
            pass
    return porcentaje_en_texto(p.get("nombre") or "")


LIMITE_CELDA_EXCEL = 32000  # Excel admite 32.767 caracteres por celda.


def recortar(texto):
    return texto if len(texto) <= LIMITE_CELDA_EXCEL else texto[:LIMITE_CELDA_EXCEL] + " …[recortado]"


def leer_excel(ruta):
    df = pd.read_excel(ruta, dtype=str)
    columna = next((c for c in df.columns if "MATRICULA" in normalizar(c)), None)
    if columna is None:
        raise ValueError("No se encontró una columna cuyo encabezado contenga 'Matricula'.")
    datos = df[[columna]].rename(columns={columna: "Matricula_Original"})
    datos["Matricula_Original"] = datos["Matricula_Original"].fillna("").astype(str).str.strip()
    datos = datos[(datos["Matricula_Original"] != "") & (datos["Matricula_Original"].str.lower() != "nan")]
    datos["Matricula_Limpia"] = datos["Matricula_Original"].map(limpiar_matricula)
    return datos.reset_index(drop=True)


def mensaje_corto(error):
    texto = getattr(error, "msg", None) or str(error)
    return texto.strip().split("\n")[0][:200]


# ---------------------------------------------------------------------------
# Revisión de una matrícula y su cadena de matrices (independiente del navegador)
# ---------------------------------------------------------------------------


def restar_anios(fecha, anios):
    try:
        return fecha.replace(year=fecha.year - anios)
    except ValueError:   # 29 de febrero
        return fecha.replace(year=fecha.year - anios, day=28)


# ---------------------------------------------------------------------------
# Traslados de círculo registral (listas entregadas por el área, 01/12/2026)
# ---------------------------------------------------------------------------
# Lista matrícula anterior -> matrícula actual (comprimida al final del archivo; se regenera con
# desarrollo/generar_traslados.py). Concordia 004->005, Betania 005->004 (mayo de 2017, masivo)
# y Anzá 035->024 (Decreto 1913 de 2006). Caucasia: regla "mismo número" 037->015. Carmen de
# Viboral 018->020: el archivo recibido era una copia del de Concordia, sin lista.
REGLAS_TRASLADO = {
    "037": ("015", True, "CAUCASIA", "regla «el resto de la matrícula queda igual»; solo predios de Caucasia"),
    "018": ("020", False, "CARMEN DE VIBORAL", "lista 018→020 pendiente (el archivo recibido no la trae)"),
}
_TRASLADOS = None


def clave_matricula(circulo, numero):
    try:
        return f"{circulo}-{int(str(numero)):07d}"
    except ValueError:
        return f"{circulo}-{numero}"


def traslados():
    """{'035-0002472': ['024-0016653', fecha, municipio], ...} (se carga la primera vez que se usa)."""
    global _TRASLADOS
    if _TRASLADOS is None:
        import base64
        import zlib
        _TRASLADOS = json.loads(zlib.decompress(base64.b64decode("".join(TRASLADOS_COMPRIMIDO.split()))))
        origen = {}
        for anterior, (actual, fecha, municipio) in _TRASLADOS.items():
            for a in actual.split(" o "):
                if a:
                    origen[a] = [anterior, fecha, municipio]
        _TRASLADOS["_origen"] = origen
    return _TRASLADOS


def destino_traslado(circulo, numero):
    """(texto para el funcionario, matrícula actual o '') de un folio trasladado."""
    clave = clave_matricula(circulo, numero)
    dato = traslados().get(clave)
    if dato:
        actual, fecha, municipio = dato
        return (f"{clave} trasladada al círculo {actual[:3]}: matrícula actual {actual}"
                + (f" (traslado del {fecha}, {municipio.title()})" if fecha else f" ({municipio.title()})")
                + " — según la lista de traslados", "" if " o " in actual else actual)
    regla = REGLAS_TRASLADO.get(circulo)
    if regla:
        nuevo, mismo_numero, municipio, nota = regla
        if mismo_numero:
            probable = clave_matricula(nuevo, numero)
            return (f"{clave} trasladada al círculo {nuevo}: matrícula actual probable {probable} ({municipio.title()}; "
                    f"{nota}) — confirmar en VUR", "")
        return f"{clave} trasladada, probablemente al círculo {nuevo} ({municipio.title()}; {nota}): buscarla en VUR", ""
    return f"{clave} trasladada a otro círculo: la matrícula actual no está en las listas de traslados; buscarla en VUR", ""


def origen_traslado(circulo, numero):
    """[matrícula anterior, fecha, municipio] si este folio se abrió por un traslado; si no, None."""
    return traslados()["_origen"].get(clave_matricula(circulo, numero))


def es_trasladado(estado_folio):
    return "TRASLAD" in normalizar(estado_folio or "")


def revisar_cadena(api, circulo, numero, db_inicial, fecha_limite, log=lambda m: None):
    """Determina si la matrícula tiene o tuvo valorización, subiendo por sus matrices.

    `api` debe ofrecer datos_basicos(circ, num) y estado_juridico(circ, num).
    Recorre las matrices por niveles (todas las del nivel 1, luego las del
    nivel 2...) sin tope de niveles. Una rama se deja de subir solo cuando:
      - el folio no tiene matriz, o
      - el folio se abrió más de MARGEN_CATASTRO_ANIOS años antes de la fecha límite
        del municipio, o
      - ya se encontró la anotación de valorización.
    MAX_FOLIOS_SEGURIDAD solo evita un recorrido descontrolado; si se alcanza,
    el resultado se marca como revisión incompleta.

    Si un folio solo tiene la CANCELACION de una valorización inscrita antes
    (en la matriz), se sigue subiendo para encontrar el gravamen original y
    a quién se le impuso.

    Devuelve dict con estado, matricula (folio con el gravamen), valorizacion,
    cancelaciones, matricula_cancelacion, cadena, niveles y notas.
    """
    cola = deque([(circulo, numero, db_inicial, 0)])
    pendientes = []   # matrices que no se pudieron revisar (se informan para la revisión manual)
    municipio_consulta = ((db_inicial or {}).get("municipio") or {}).get("nombre") or ""
    vistos = {f"{circulo}-{numero}"}
    cadena, notas = [], []
    folios = 0
    cancelacion_previa = None   # (folio, anotaciones) de una cancelación sin su gravamen
    anotaciones_por_folio = {}
    datos_por_folio = {}   # datos básicos de cada folio revisado (para buscar dueños en su matriz)
    afectaciones = []      # (folio, anotación) de afectaciones de inenajenabilidad por valorización
    otros_entes = []       # (folio, anotación, ente) de valorización municipal (informativa)
    no_reconocidas = []    # folios con anotaciones que no se pudieron leer
    aviso_sin_fecha = False
    incompleta = False
    nivel_max = 0

    def resultado(estado, matricula="", valorizacion=(), cancelaciones=(), matricula_canc="", nivel=None):
        return {"estado": estado, "matricula": matricula, "nivel": nivel, "valorizacion": list(valorizacion),
                "cancelaciones": list(cancelaciones), "matricula_cancelacion": matricula_canc,
                "cadena": cadena, "niveles": nivel_max, "notas": list(dict.fromkeys(notas)),
                "anotaciones_folio": anotaciones_por_folio.get(matricula, []),
                "afectaciones": afectaciones, "no_reconocidas": no_reconocidas, "otros_entes": otros_entes,
                "anotaciones_inicial": anotaciones_por_folio.get(f"{circulo}-{numero}", []),
                "datos_folio": datos_por_folio.get(matricula, {})}

    while cola:
        circ, num, db, nivel = cola.popleft()
        nivel_max = max(nivel_max, nivel)
        etiqueta = f"{circ}-{num}"
        apertura = parsear_fecha(db.get("fechaAperturaFolio"))
        ej = api.estado_juridico(circ, num)
        if ej is None:
            ej = api.estado_juridico(circ, num)  # un reintento ante respuesta vacía
        if ej is None:
            notas.append(f"{etiqueta}: VUR no devolvió el estado jurídico (dos intentos)")
            incompleta = True
        anotaciones = [parsear_anotacion(t) for t in (ej or {}).get("textoAnotaciones") or []]
        for a in anotaciones:
            a["municipio_consulta"] = municipio_consulta   # para reconocer el ente por la resolución del proyecto
        anotaciones_por_folio[etiqueta] = anotaciones
        datos_por_folio[etiqueta] = db
        analisis, otras = separar_por_ente(analizar_folio(anotaciones))
        otros_entes.extend((etiqueta, a, ente) for a, ente in otras)
        valorizacion, cancelaciones, estado = analisis["valorizacion"], analisis["cancelaciones"], analisis["estado"]
        afectaciones.extend((etiqueta, a) for a in analisis["afectaciones"])
        motivos_formato, notas_formato = describir_no_reconocidas(etiqueta, anotaciones)
        no_reconocidas.extend(motivos_formato)
        notas.extend(notas_formato)
        folios += 1
        extra = f"; valorización {', '.join(sorted({e.lower() for _, e in otras}))} informativa" if otras else ""
        cadena.append(f"{etiqueta} (nivel {nivel}, apertura {db.get('fechaAperturaFolio') or '?'}, "
                      f"{len(anotaciones)} anotaciones: {estado}{extra})")
        log(f"  nivel {nivel} {etiqueta}: {estado} ({len(anotaciones)} anotaciones)")

        if valorizacion:
            if cancelacion_previa and estado == "GRAVADA":
                # Gravamen vigente en la matriz pero cancelado en el folio hijo.
                canc_folio, canc = cancelacion_previa
                return resultado("GRAVAMEN CANCELADO", etiqueta, valorizacion, canc, canc_folio, nivel)
            return resultado(estado, etiqueta, valorizacion, cancelaciones, etiqueta if cancelaciones else "", nivel)
        if cancelaciones and not cancelacion_previa:
            cancelacion_previa = (etiqueta, cancelaciones)
            notas.append(f"{etiqueta}: tiene cancelación de valorización sin el gravamen original; "
                         "se busca el gravamen en sus matrices")

        matrices = list(db.get("matriculasMatriz") or [])
        # Un traslado de círculo es el MISMO predio con otro número: se revisa siempre, sin importar la
        # fecha límite, como si fuera una matriz más.
        enlaces = []
        if es_trasladado(db.get("estadoFolio")):
            texto, actual = destino_traslado(circ, num)
            notas.append(texto)
            if actual:
                enlaces.append(actual)
            else:
                pendientes.append(f"{etiqueta} (traslado: matrícula actual por confirmar)")
                incompleta = True
        origen = origen_traslado(circ, num)
        if origen:
            notas.append(f"{etiqueta} se abrió por traslado de la {origen[0]} ({origen[1] or 'sin fecha'}, "
                         f"{origen[2].title()}): se revisa también el folio anterior")
            enlaces.append(origen[0])
        for m in enlaces:
            partes = separar_matricula(m)
            if partes and m not in vistos and f"{partes[0]}-{partes[1]}" not in vistos:
                vistos.add(m)
                db_m = api.datos_basicos(*partes)
                if db_m:
                    cola.append((partes[0], partes[1], db_m, nivel + 1))
                else:
                    pendientes.append(m)
                    notas.append(f"{m} (traslado): VUR no devolvió datos")
                    incompleta = True
        if not matrices:
            continue
        corte = restar_anios(fecha_limite, MARGEN_CATASTRO_ANIOS) if fecha_limite else None
        if corte and apertura and apertura <= corte and not cancelacion_previa:
            notas.append(f"{etiqueta}: folio abierto el {apertura:%d/%m/%Y}, más de {MARGEN_CATASTRO_ANIOS} años antes "
                         f"de la fecha límite {fecha_limite:%d/%m/%Y}; no se suben sus matrices")
            continue
        if fecha_limite and apertura and apertura <= fecha_limite and not cancelacion_previa:
            notas.append(f"{etiqueta}: folio abierto el {apertura:%d/%m/%Y}, antes de la fecha límite "
                         f"{fecha_limite:%d/%m/%Y} pero dentro del margen de {MARGEN_CATASTRO_ANIOS} años: se revisa "
                         "su mayor extensión (el proyecto pudo gravarla con los datos de catastro anteriores)")
        if len(matrices) > MAX_MATRICES_POR_FOLIO:
            notas.append(f"{etiqueta}: tiene {len(matrices)} matrículas matriz (englobe); no se revisan una por una "
                         "para no agotar el cupo diario de VUR: revisión manual de estas matrices: "
                         + ", ".join(matrices))
            pendientes.extend(matrices)
            incompleta = True
            continue
        if not apertura and not aviso_sin_fecha:
            notas.append(f"{etiqueta}: sin fecha de apertura; se revisan sus matrices por precaución")
        if not fecha_limite and not aviso_sin_fecha:
            notas.append("Municipio sin fecha de proyecto: se suben todas las matrices")
            aviso_sin_fecha = True
        if hasattr(api, "precargar"):  # datos de todas las matrices del folio, varias a la vez
            cupo = max(MAX_FOLIOS_SEGURIDAD - folios - len(cola), 0)
            api.precargar([f"datosBasicos/{TIPO_CONSULTA}/{c}-{n}" for c, n in
                           filter(None, (separar_matricula(m) for m in matrices if m not in vistos))][:cupo])
        for m in matrices:
            if m in vistos:
                continue
            if folios + len(cola) >= MAX_FOLIOS_SEGURIDAD:
                pendientes.extend(x for x in matrices if x not in vistos)
                notas.append(f"Tope de seguridad de {MAX_FOLIOS_SEGURIDAD} folios alcanzado; "
                             f"sin revisar: {', '.join(x for x in matrices if x not in vistos)}")
                incompleta = True
                cola.clear()
                break
            partes = separar_matricula(m)
            if not partes:
                notas.append(f"Matriz con formato no reconocido: {m}")
                continue
            vistos.add(m)
            db_m = api.datos_basicos(*partes) or api.datos_basicos(*partes)  # un reintento
            if not db_m:
                notas.append(f"Matriz {m}: VUR no devolvió datos (dos intentos); no se pudo revisar")
                pendientes.append(m)
                incompleta = True
                continue
            cola.append((partes[0], partes[1], db_m, nivel + 1))

    if cancelacion_previa:
        canc_folio, canc = cancelacion_previa
        notas.append("No se encontró el gravamen original en las matrices revisadas")
        return resultado("GRAVAMEN CANCELADO", "", (), canc, canc_folio)
    final = resultado(ESTADO_INCOMPLETO if incompleta else "NO GRAVADA")
    final["pendientes"] = list(dict.fromkeys(pendientes))
    return final


# ---------------------------------------------------------------------------
# Excepciones de control
# ---------------------------------------------------------------------------


class SesionExpirada(Exception):
    pass


class NavegadorCerrado(Exception):
    pass


class PerfilChromeOcupado(Exception):
    """Hay un Chrome abierto con el perfil de VUR que no se abrió desde el programa."""


class ProcesoDetenido(Exception):
    pass


class LimiteDiario(Exception):
    pass


class ErrorVUR(Exception):
    pass


# ---------------------------------------------------------------------------
# Cliente VUR (sesión de Chrome + servicios JSON)
# ---------------------------------------------------------------------------

JS_FETCH = r"""
const url = arguments[0];
const listo = arguments[arguments.length - 1];
fetch(url, {credentials: 'include'})
  .then(async r => listo({status: r.status, url: r.url,
                          tipo: r.headers.get('content-type') || '', texto: await r.text()}))
  .catch(e => listo({error: String(e)}));
"""

# Datos básicos de las matrices de un mismo folio: se piden de a CONSULTAS_PARALELAS a la
# vez (no gasta más cupo: son consultas que igual se harían, una tras otra). Si cualquier
# respuesta del lote falla, se desactiva para el resto del proceso y se sigue de a una.
CONSULTAS_PARALELAS = 3

JS_FETCH_VARIOS = r"""
const urls = arguments[0], limite = arguments[1];
const listo = arguments[arguments.length - 1];
const res = new Array(urls.length);
let siguiente = 0;
async function trabajador() {
  while (siguiente < urls.length) {
    const k = siguiente++;
    try {
      const r = await fetch(urls[k], {credentials: 'include'});
      res[k] = {status: r.status, url: r.url, tipo: r.headers.get('content-type') || '', texto: await r.text()};
    } catch (e) { res[k] = {error: String(e)}; }
  }
}
Promise.all(Array.from({length: Math.min(limite, urls.length)}, trabajador)).then(() => listo(res));
"""

# Chrome NORMAL en vez de "controlado por software de prueba": el programa abre Chrome
# como lo abriría el usuario (con el perfil del aplicativo y un puerto de depuración solo
# en este equipo, 127.0.0.1) y se conecta a él. Así no aparece la barra de "software de
# prueba", Chrome ofrece guardar la clave de VUR y, si ese Chrome ya estaba abierto, el
# programa trabaja en una pestaña nueva sin tocar las demás. Si la política del equipo
# no lo permite, se usa el modo anterior.
PUERTO_CHROME = 9333


def ruta_chrome():
    """chrome.exe instalado (Windows) o el Chrome/Chromium del sistema."""
    import shutil
    for variable in ("PROGRAMFILES", "PROGRAMFILES(X86)", "LOCALAPPDATA"):
        base = os.environ.get(variable)
        if base:
            candidato = Path(base) / "Google" / "Chrome" / "Application" / "chrome.exe"
            if candidato.is_file():
                return str(candidato)
    return shutil.which("chrome") or shutil.which("google-chrome") or shutil.which("chromium")


def perfil_en_uso(perfil=None):
    """True si otro Chrome tiene abierto el perfil del aplicativo (Windows: 'lockfile' bloqueado)."""
    perfil = Path(perfil or PERFIL_CHROME)
    bloqueo = perfil / "lockfile"
    if bloqueo.exists():
        try:
            bloqueo.unlink()  # si Chrome está cerrado el archivo es un resto y se puede borrar
        except PermissionError:
            return True
        except OSError:
            return False
    return (perfil / "SingletonLock").is_symlink()  # Linux/macOS


MENSAJE_PERFIL_OCUPADO = (
    "Hay una ventana de Chrome abierta con el perfil de VUR que no se abrió desde este programa "
    "(por ejemplo, con el atajo para guardar la clave). Así el programa no puede conectarse a ella.\n\n"
    "Cierre TODAS las ventanas de ese Chrome y vuelva a pulsar «Iniciar consultas». El programa lo "
    "abrirá de nuevo, con su sesión y su clave guardada.")


def puerto_abierto(puerto, espera=0.3):
    import socket
    try:
        with socket.create_connection(("127.0.0.1", puerto), timeout=espera):
            return True
    except OSError:
        return False

# ---------------------------------------------------------------------------
# Actualización automática desde GitHub
# ---------------------------------------------------------------------------
# Al abrir y cada REVISAR_ACTUALIZACION_HORAS horas el programa mira qué versión está
# publicada. Si es más nueva, pregunta al usuario; si acepta, la descarga, verifica que
# sea Python válido y que pasen TODAS las pruebas automáticas, guarda la versión actual
# en respaldos y se reinicia. Si algo falla, no cambia nada. Cuando el repositorio deje
# de ser público (lanzamiento oficial), basta con cambiar URL_PROGRAMA.
URL_PROGRAMA = "https://raw.githubusercontent.com/alexandergomezsif/VUR_AUTOMATIZACION_GOBANT/main/vur_valorizacion.py"
REVISAR_ACTUALIZACION_HORAS = 4


def version_tupla(version):
    """'2026.10.30-3' -> (2026, 10, 30, 3) para comparar versiones."""
    return tuple(int(n) for n in re.findall(r"\d+", version or ""))


def _leer_url(url, limite=None, timeout=15):
    import urllib.request
    cabeceras = {"User-Agent": f"VUR-Valorizacion/{VERSION_APLICATIVO}", "Cache-Control": "no-cache"}
    if limite:
        cabeceras["Range"] = f"bytes=0-{limite}"
    with urllib.request.urlopen(urllib.request.Request(url, headers=cabeceras), timeout=timeout) as r:
        return r.read() if not limite else r.read(limite + 1)


def version_en_texto(texto):
    m = re.search(r'^VERSION_APLICATIVO = "([^"]+)"', texto, re.M)
    return m.group(1) if m else None


def version_publicada():
    """Versión publicada en GitHub (lee solo el comienzo del archivo) o None si no hay conexión."""
    try:
        return version_en_texto(_leer_url(URL_PROGRAMA, limite=30000, timeout=8).decode("utf-8", "replace"))
    except Exception:  # noqa: BLE001 - sin internet o GitHub bloqueado: simplemente no se ofrece
        return None


def validar_programa(ruta, probar=True):
    """Comprueba un vur_valorizacion.py descargado. Devuelve (ok, explicación)."""
    import subprocess
    import sys
    try:
        texto = Path(ruta).read_text(encoding="utf-8")
        compile(texto, str(ruta), "exec")
    except (OSError, UnicodeDecodeError, SyntaxError) as e:
        return False, f"el archivo descargado no es válido ({type(e).__name__})"
    if not version_en_texto(texto):
        return False, "el archivo descargado no indica su versión"
    if not probar:
        return True, "válido"
    python = Path(sys.executable)
    if python.name.lower() == "pythonw.exe" and python.with_name("python.exe").exists():
        python = python.with_name("python.exe")
    try:
        r = subprocess.run([str(python), str(ruta), "--probar"], capture_output=True, text=True, timeout=300,
                           creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    except (OSError, subprocess.TimeoutExpired) as e:
        return False, f"no se pudieron ejecutar las pruebas ({type(e).__name__})"
    salida = (r.stdout or "") + (r.stderr or "")
    try:  # para soporte: qué prueba falló
        CARPETA_USUARIO.mkdir(parents=True, exist_ok=True)
        (CARPETA_USUARIO / "pruebas_actualizacion.log").write_text(salida, encoding="utf-8")
    except OSError:
        pass
    if "TODAS LAS PRUEBAS PASARON" not in salida:
        fallas = [l.split(" ... ")[0] for l in salida.splitlines() if l.endswith(("... FAIL", "... ERROR"))]
        return False, ("la versión nueva no pasó las pruebas automáticas en este equipo"
                       + (f" ({'; '.join(fallas[:3])})" if fallas else "")
                       + f". Detalle en {CARPETA_USUARIO / 'pruebas_actualizacion.log'}")
    return True, "pasó las pruebas automáticas"


def instalar_actualizacion(log=lambda m: None):
    """Descarga, valida y reemplaza este archivo. Devuelve (ok, explicación)."""
    actual = Path(__file__).resolve()
    temporal = actual.with_name("~vur_valorizacion_nuevo.py")
    try:
        temporal.write_bytes(_leer_url(URL_PROGRAMA, timeout=60))
    except Exception as e:  # noqa: BLE001
        return False, f"no se pudo descargar ({type(e).__name__})"
    log("Actualización descargada; ejecutando las pruebas automáticas de la versión nueva...")
    ok, motivo = validar_programa(temporal)
    if not ok:
        try:
            temporal.unlink()
        except OSError:
            pass
        return False, motivo
    respaldo = CARPETA_RAIZ / "respaldos"
    try:
        respaldo.mkdir(parents=True, exist_ok=True)
        (respaldo / f"vur_valorizacion_{VERSION_APLICATIVO}.py").write_bytes(actual.read_bytes())
        os.replace(temporal, actual)
    except OSError as e:
        return False, f"no se pudo reemplazar el programa ({type(e).__name__})"
    return True, f"instalada; la versión anterior quedó en respaldos\\vur_valorizacion_{VERSION_APLICATIVO}.py"


# ---------------------------------------------------------------------------
# Conector VUR: extensión para trabajar en una PESTAÑA del Chrome normal del usuario
# ---------------------------------------------------------------------------
# Chrome (desde la versión 136) no permite que un programa controle el perfil normal del
# usuario. Por eso, en lugar de controlar Chrome, el usuario instala una extensión propia
# (Ayuda > Instalar conector de Chrome). La extensión vive en las pestañas de VUR: desde
# ahí hace las mismas consultas que antes hacía Selenium, con la sesión que el usuario
# inició, y se las pasa a este programa por una conexión que solo existe dentro del
# equipo (127.0.0.1). La extensión no ejecuta código que le mande el programa: solo sabe
# hacer tres cosas (consultar una dirección de VUR, informar en qué página está y abrir
# la página de inicio). El programa solo acepta mensajes de esa extensión.

PUERTO_CONECTOR = 47321
VERSION_CONECTOR = "1.1.0"
ID_CONECTOR = "ibjeklednnnddapcoiinbpeihhoabbpe"   # fijo, derivado de la clave pública del manifiesto
CARPETA_CONECTOR = CARPETA_USUARIO / "conector_chrome"
LATIDO_CONECTOR_S = 45   # si ninguna pestaña de VUR se reporta en este tiempo, se da por cerrada
# Espera larga de cada sondeo. Chrome termina el proceso de fondo de una extensión cuando una
# petición tarda más de 30 s en responder; con 10 s queda margen y no se pierde el trabajo.
SONDEO_CONECTOR_S = 10
# Si la pestaña a la que se le entregó un trabajo no lo acepta en este tiempo (Chrome la
# descartó, congeló, recargó o cerró), el trabajo pasa a otra pestaña.
ACEPTACION_CONECTOR_S = 6
REASIGNACIONES_CONECTOR = 3
# Una pestaña oculta solo recibe trabajo si no hay una visible reportándose: Chrome limita
# a las pestañas de fondo, y es más probable que las descarte o las congele.
PREFERENCIA_VISIBLE_S = 10

EXTENSION_CHROME = {
    "manifest.json": """{
  "manifest_version": 3,
  "name": "Conector VUR - Gobernación de Antioquia",
  "version": "VERSION_CONECTOR",
  "description": "Conecta las pestañas de VUR con el programa de consulta de valorización (Secretaría de Infraestructura). Solo se comunica con el propio equipo (127.0.0.1).",
  "key": "CLAVE_MANIFIESTO",
  "icons": {"128": "icono128.png"},
  "background": {"service_worker": "background.js"},
  "content_scripts": [{"matches": ["https://www.vur.gov.co/*", "https://vur.gov.co/*"],
                       "js": ["content.js"], "run_at": "document_idle"}],
  "host_permissions": ["http://127.0.0.1:PUERTO_CONECTOR/*"]
}
""",
    "background.js": """// Puente entre la pestaña de VUR (content.js) y el programa local (127.0.0.1).
const PROGRAMA = "http://127.0.0.1:PUERTO_CONECTOR";
const pestanaDe = {};   // id de pestaña de Chrome -> identificador que usa content.js
const avisar = (ruta, datos) => fetch(PROGRAMA + ruta, {method: "POST", headers: {"Content-Type": "application/json"},
                                                      body: JSON.stringify(datos)}).catch(() => {});
chrome.runtime.onMessage.addListener((mensaje, remitente, responder) => {
  const ruta = {sondeo: "/sondeo", acepto: "/acepto", resultado: "/resultado", adios: "/adios"}[mensaje.tipo] || "/sondeo";
  const idPestana = remitente.tab && remitente.tab.id;
  if (idPestana !== undefined && mensaje.pestana) pestanaDe[idPestana] = mensaje.pestana;
  fetch(PROGRAMA + ruta, {method: "POST", headers: {"Content-Type": "application/json"},
                          body: JSON.stringify(mensaje)})
    .then(r => r.status === 200 ? r.json() : {})
    .then(async respuesta => {
      if (respuesta.trabajo && idPestana !== undefined) {
        // Si Chrome cerró, descartó o congeló la pestaña mientras esperaba, el trabajo no se
        // puede hacer aquí: se devuelve enseguida para que otra pestaña lo tome.
        let viva = true;
        try { const t = await chrome.tabs.get(idPestana); viva = !(t.discarded || t.frozen); } catch (e) { viva = false; }
        if (!viva) {
          avisar("/devuelvo", {id: respuesta.trabajo.id, pestana: mensaje.pestana, motivo: "pestaña no disponible"});
          return;
        }
      }
      responder(respuesta);
    })
    .catch(() => responder({error: "programa_cerrado"}));
  return true;  // la respuesta llega después (consulta en espera)
});
chrome.tabs.onRemoved.addListener(idPestana => {
  if (pestanaDe[idPestana]) { avisar("/adios", {pestana: pestanaDe[idPestana]}); delete pestanaDe[idPestana]; }
});
""",
    "content.js": """// Corre dentro de cada pestaña de VUR. Pide trabajo al programa y lo hace con la sesión
// de esta pestaña. Solo sabe: consultar direcciones de VUR y abrir otra página de VUR.
(async function () {
  const version = chrome.runtime.getManifest().version;
  const pestana = Math.random().toString(36).slice(2, 10);   // identifica esta carga de la pestaña
  const esperar = ms => new Promise(r => setTimeout(r, ms));
  const enviar = m => chrome.runtime.sendMessage(Object.assign({pestana}, m)).catch(e => ({error: String(e)}));
  const esDeVur = u => { try { return new URL(u).hostname.endsWith("vur.gov.co"); } catch (e) { return false; } };
  async function traer(url) {   // una consulta a VUR con tope de tiempo: la pestaña siempre responde
    const control = new AbortController();
    const tope = setTimeout(() => control.abort(), 60000);
    try {
      const r = await fetch(url, {credentials: "include", signal: control.signal});
      return {status: r.status, url: r.url, tipo: r.headers.get("content-type") || "", texto: await r.text()};
    } catch (e) { return {error: String(e)}; }
    finally { clearTimeout(tope); }
  }
  async function consultar(urls, limite) {
    const res = new Array(urls.length);
    let siguiente = 0;
    async function trabajador() {
      while (siguiente < urls.length) {
        const k = siguiente++;
        res[k] = esDeVur(urls[k]) ? await traer(urls[k]) : {error: "dirección no permitida"};
      }
    }
    await Promise.all(Array.from({length: Math.max(1, Math.min(limite || 1, urls.length))}, trabajador));
    return res;
  }
  while (true) {
    const r = await enviar({tipo: "sondeo", url: location.href, version,
                            visible: document.visibilityState === "visible"});
    if (!r || r.error) { await esperar(4000); continue; }   // programa cerrado: se reintenta
    const t = r.trabajo;
    if (!t) continue;
    await enviar({tipo: "acepto", id: t.id});   // si esto no llega, el programa se lo da a otra pestaña
    if (t.tipo === "navegar" && esDeVur(t.url)) {
      await enviar({tipo: "resultado", id: t.id, datos: "ok"});
      await enviar({tipo: "adios"});   // esta carga termina; la página nueva se reporta con otro identificador
      location.href = t.url;   // la página nueva vuelve a cargar este script
      return;
    }
    if (t.tipo === "consultar") {
      await enviar({tipo: "resultado", id: t.id, datos: await consultar(t.urls, t.limite)});
    }
  }
})();
""",
}
# Clave pública del manifiesto: fija el identificador de la extensión (ID_CONECTOR).
CLAVE_MANIFIESTO = "MIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIBCgKCAQEAyR7E69rmGiqUbbnYSlfRyBjSKdtwyGSI0TIjAgZqwdoWD7Rqt04s512UIYVBJ1DZUbUFqQvXgm+rWCKtKAN0f11VHskWOJL1tzmAEiAPij1lJdxSZp8lZ5RPwQONAXrOgYtuZttMtgtled29vMun+Z9W/+d2q/rUDTFuOYUNIQInmtFpC0HZMCR8hl22gwp7upPDdl+NEBhatyB9JNQc8SZjq7rLIAbBWppJoCeYj5Pz4xAqtpmROmOl4T1WOg3n2aIhIJHPGSOkk31NYh/L3RSNPFXudHAH5TmED75PRrTrx0WwU4DxSuBi1G/K8w5vmF8jU8b9ATMgcJv634SyTwIDAQAB"
EXTENSION_CHROME = {nombre: texto.replace("VERSION_CONECTOR", VERSION_CONECTOR)
                    .replace("PUERTO_CONECTOR", str(PUERTO_CONECTOR)).replace("CLAVE_MANIFIESTO", CLAVE_MANIFIESTO)
                    for nombre, texto in EXTENSION_CHROME.items()}


def preparar_conector():
    """Escribe la extensión en CARPETA_CONECTOR (para 'Cargar descomprimida' en Chrome)."""
    import base64
    CARPETA_CONECTOR.mkdir(parents=True, exist_ok=True)
    for nombre, texto in EXTENSION_CHROME.items():
        (CARPETA_CONECTOR / nombre).write_text(texto, encoding="utf-8")
    (CARPETA_CONECTOR / "icono128.png").write_bytes(
        base64.b64decode("".join(RECURSOS["conector_icono128.png"].split())))
    return CARPETA_CONECTOR


class _NoHace:
    """Partes de Selenium que en el conector no hacen nada (no hay marcos ni alertas que manejar)."""

    @property
    def alert(self):
        raise NoAlertPresentException()

    def default_content(self):
        pass

    def stop(self):
        pass


class ConectorChrome:
    """Puente con la extensión. Se comporta como el "driver" de Selenium que usa VURClient
    (execute_async_script, current_url, get, window_handles), así el resto no cambia."""

    def __init__(self, puerto=PUERTO_CONECTOR, origen=f"chrome-extension://{ID_CONECTOR}"):
        self.puerto, self.origen = puerto, origen
        self._trabajos = queue.Queue()
        self._resultados = {}
        self._lock = threading.Lock()
        self._siguiente = 0
        self._pestanas = {}          # id de carga de pestaña -> {latido, visible, url}
        self.ultimo_latido = None
        self.url_actual = ""
        self.version_extension = ""
        self.avisar = lambda mensaje: None   # el programa pone aquí su registro
        self.timeout = TIMEOUT_API
        self.switch_to = self.service = _NoHace()
        self._servidor = None

    # --- servidor local ---
    def iniciar(self):
        """Abre el puerto local. Devuelve False si otro programa ya lo usa."""
        from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
        puente = self

        class Manejador(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_POST(self):
                if self.headers.get("Origin") != puente.origen:   # solo la extensión del aplicativo
                    self.send_response(403)
                    self.end_headers()
                    return
                try:
                    largo = int(self.headers.get("Content-Length") or 0)
                    mensaje = json.loads(self.rfile.read(largo) or b"{}")
                except (ValueError, OSError):
                    mensaje = {}
                respuesta = puente._atender(self.path, mensaje)
                cuerpo = json.dumps(respuesta).encode("utf-8")
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(cuerpo)))
                self.end_headers()
                self.wfile.write(cuerpo)

        try:
            self._servidor = ThreadingHTTPServer(("127.0.0.1", self.puerto), Manejador)
        except OSError:
            return False
        self._servidor.daemon_threads = True
        threading.Thread(target=self._servidor.serve_forever, daemon=True).start()
        return True

    def detener(self):
        if self._servidor:
            self._servidor.shutdown()
            self._servidor.server_close()
            self._servidor = None

    def _atender(self, ruta, mensaje):
        import time
        pestana = str(mensaje.get("pestana") or "")   # vacío con la extensión 1.0.0
        if ruta == "/sondeo":
            ahora = time.time()
            visible = bool(mensaje.get("visible", True))
            with self._lock:
                self.ultimo_latido = ahora
                self.url_actual = str(mensaje.get("url") or "")
                self.version_extension = str(mensaje.get("version") or "")
                if pestana:
                    self._pestanas[pestana] = {"latido": ahora, "visible": visible, "url": self.url_actual}
                    for clave in [k for k, p in self._pestanas.items() if ahora - p["latido"] > LATIDO_CONECTOR_S]:
                        del self._pestanas[clave]
            if pestana and not visible and self._hay_visible():
                time.sleep(min(PREFERENCIA_VISIBLE_S, SONDEO_CONECTOR_S))   # cede el trabajo a la visible
                return {}
            try:
                trabajo = self._trabajos.get(timeout=SONDEO_CONECTOR_S)   # espera larga: respuesta inmediata
            except queue.Empty:
                return {}
            with self._lock:
                espera = self._resultados.get(trabajo["id"])
                if not espera:
                    return {}                     # ya se resolvió o se desistió
                espera["asignado"] = time.time()
                espera["pestana"] = pestana
                espera["aceptado"] = not pestana  # la extensión antigua no confirma: se da por aceptado
            return {"trabajo": trabajo}
        if ruta == "/acepto":
            with self._lock:
                espera = self._resultados.get(mensaje.get("id"))
                if espera and espera.get("pestana") == pestana:
                    espera["aceptado"] = True
            return {}
        if ruta == "/devuelvo":   # la extensión avisa que la pestaña a la que iba el trabajo ya no sirve
            with self._lock:
                espera = self._resultados.get(mensaje.get("id"))
                devolver = bool(espera and espera.get("pestana") == pestana and not espera["aceptado"]
                                and espera["asignado"])
                if devolver:
                    espera["asignado"], espera["pestana"] = None, ""
                    espera["reasignaciones"] += 1
                    trabajo = espera["trabajo"]
            if devolver:
                self.avisar(f"Conector: {mensaje.get('motivo') or 'pestaña no disponible'}; la consulta pasa a otra "
                            "pestaña.")
                self._trabajos.put(trabajo)
            return {}
        if ruta == "/adios":      # la pestaña se cerró: deja de contar
            with self._lock:
                self._pestanas.pop(pestana, None)
            return {}
        if ruta == "/resultado":
            with self._lock:
                espera = self._resultados.get(mensaje.get("id"))
            if espera and not espera["listo"].is_set():   # el primero en responder gana
                espera["datos"] = mensaje.get("datos")
                espera["listo"].set()
            return {}
        return {}

    def _hay_visible(self):
        import time
        ahora = time.time()
        with self._lock:
            return any(p["visible"] and ahora - p["latido"] < PREFERENCIA_VISIBLE_S for p in self._pestanas.values())

    def pestanas(self):
        """(pestañas de VUR reportándose, de ellas visibles)."""
        import time
        ahora = time.time()
        with self._lock:
            vivas = [p for p in self._pestanas.values() if ahora - p["latido"] < LATIDO_CONECTOR_S]
        return len(vivas), sum(1 for p in vivas if p["visible"])

    def conectado(self):
        import time
        return bool(self.ultimo_latido) and time.time() - self.ultimo_latido < LATIDO_CONECTOR_S

    def _encargar(self, trabajo, timeout=None):
        """Entrega un trabajo a una pestaña y espera el resultado. Si la pestaña que lo recibió no lo
        acepta a tiempo (Chrome la descartó, congeló, recargó o cerró), se lo pasa a otra."""
        import time
        with self._lock:
            self._siguiente += 1
            trabajo["id"] = self._siguiente
            espera = self._resultados[trabajo["id"]] = {"listo": threading.Event(), "datos": None, "asignado": None,
                                                        "aceptado": False, "pestana": "", "reasignaciones": 0,
                                                        "trabajo": trabajo}
        self._trabajos.put(trabajo)
        limite = time.time() + (timeout or self.timeout)
        try:
            while True:
                if espera["listo"].wait(0.5):
                    return espera["datos"]
                with self._lock:
                    asignado, aceptado, veces = espera["asignado"], espera["aceptado"], espera["reasignaciones"]
                if asignado and not aceptado and time.time() - asignado > ACEPTACION_CONECTOR_S:
                    if veces >= REASIGNACIONES_CONECTOR:
                        raise TimeoutException("Ninguna pestaña de VUR tomó la consulta (¿se cerraron o Chrome "
                                               "las suspendió?).")
                    with self._lock:
                        espera["asignado"], espera["pestana"] = None, ""
                        espera["reasignaciones"] += 1
                    self.avisar(f"Conector: una pestaña de VUR no tomó la consulta; se pasa a otra "
                                f"(intento {veces + 2}).")
                    self._trabajos.put(trabajo)
                if time.time() > limite:
                    raise TimeoutException("La pestaña de VUR no respondió a tiempo (¿se cerró o VUR está lento?).")
        finally:
            with self._lock:
                self._resultados.pop(trabajo["id"], None)

    # --- lo que usa VURClient (mismo nombre que en Selenium) ---
    @property
    def window_handles(self):
        if not self.conectado():
            raise WebDriverException("No hay una pestaña de VUR abierta con el conector.")
        return ["vur"]

    @property
    def current_url(self):
        return self.url_actual if self.conectado() else ""

    def set_script_timeout(self, segundos):
        self.timeout = segundos

    def execute_async_script(self, js, *args):
        if js is JS_FETCH:
            return (self._encargar({"tipo": "consultar", "urls": [args[0]], "limite": 1}) or [None])[0]
        if js is JS_FETCH_VARIOS:
            return self._encargar({"tipo": "consultar", "urls": list(args[0]), "limite": int(args[1])})
        raise JavascriptException("El conector solo hace consultas a VUR.")

    def get(self, url):
        import time
        if not self.conectado():
            abrir_en_chrome_del_usuario(url)
        else:
            self._encargar({"tipo": "navegar", "url": url}, timeout=30)
        limite = time.time() + 60
        with self._lock:
            conocidas, antes = set(self._pestanas), self.ultimo_latido
        while time.time() < limite:   # espera a que la página nueva (carga nueva) se reporte
            with self._lock:
                nueva = any(k not in conocidas for k in self._pestanas)
            if self.conectado() and (nueva or (not conocidas and self.ultimo_latido != antes)):
                return
            time.sleep(0.25)

    def quit(self):
        pass


def abrir_en_chrome_del_usuario(url):
    """Abre la dirección en una pestaña nueva del Chrome que el usuario ya tiene abierto."""
    import subprocess
    import webbrowser
    exe = ruta_chrome()
    if exe:
        subprocess.Popen([exe, url])   # con Chrome abierto, abre una pestaña en la ventana activa
    else:
        webbrowser.open(url)


def conector_conocido():
    """True si la extensión ya se reportó alguna vez en este usuario (entonces se usa por defecto)."""
    return (CARPETA_USUARIO / "conector_visto.txt").exists()


def marcar_conector_visto(version):
    try:
        CARPETA_USUARIO.mkdir(parents=True, exist_ok=True)
        (CARPETA_USUARIO / "conector_visto.txt").write_text(f"{datetime.now():%Y-%m-%d %H:%M} {version}",
                                                            encoding="utf-8")
    except OSError:
        pass


CONECTOR = ConectorChrome()   # uno solo por programa; se inicia al abrir la ventana


class VURClient:
    def __init__(self, log, notificar=lambda estado: None):
        self.log = log
        self.notificar = notificar  # informa el estado de la sesión al semáforo de la ventana
        self.driver = None
        self.renovada = datetime.now()  # última recarga de la página de inicio (renueva la sesión)
        self.consultas = 0          # peticiones reales a VUR (cuentan para el cupo diario)
        self.consultas_cache = 0    # respuestas reutilizadas sin consultar a VUR
        self._cache = {}
        self.paralelo = CONSULTAS_PARALELAS
        self._precargadas = set()   # pedidas en paralelo: no se cuentan como "reutilizadas"

    # --- Navegador ---------------------------------------------------------

    def iniciar_navegador(self):
        """Prefiere el conector (pestaña en el Chrome del usuario). Si no está instalado, abre
        (o reutiliza) un Chrome normal aparte; si tampoco se puede, usa el modo anterior."""
        self._proceso = None
        if CONECTOR.conectado() or conector_conocido():
            self.modo = "conector"
            self.driver = CONECTOR
            CONECTOR.avisar = self.log
            if not CONECTOR.conectado():
                self.log("Abriendo VUR en una pestaña de su Chrome (conector)...")
                CONECTOR.get(URL_INICIO)
            if CONECTOR.conectado():
                self.log("Conector VUR activo: se trabaja en una pestaña de su Chrome.")
                self.driver.set_script_timeout(TIMEOUT_API)
                self.notificar("esperando")
                return
            self.log("El conector no respondió (¿extensión desactivada?); se abre Chrome aparte.")
            self.driver = None
        self.modo = "normal"
        try:
            self._conectar_chrome_normal()
        except PerfilChromeOcupado:
            raise  # ningún modo puede abrir un perfil ocupado: se le explica al usuario
        except Exception as e:  # noqa: BLE001 - cualquier falla aquí tiene un plan B
            self.log(f"No se pudo usar Chrome normal ({type(e).__name__}: {mensaje_corto(e)}); "
                     "se abre en modo de prueba.")
            if self._proceso:
                self._proceso.terminate()
                try:
                    self._proceso.wait(timeout=8)  # que libere el perfil antes de abrirlo de nuevo
                except Exception:  # noqa: BLE001
                    pass
                self._proceso = None
            self.modo = "prueba"
            self._iniciar_modo_prueba()
        self.driver.set_script_timeout(TIMEOUT_API)
        self.notificar("esperando")

    def _conectar_chrome_normal(self):
        import subprocess
        import time
        ya_abierto = puerto_abierto(PUERTO_CHROME)
        if not ya_abierto and perfil_en_uso():
            raise PerfilChromeOcupado(MENSAJE_PERFIL_OCUPADO)
        if not ya_abierto:
            exe = ruta_chrome()
            if not exe:
                raise FileNotFoundError("no se encontró chrome.exe")
            PERFIL_CHROME.mkdir(parents=True, exist_ok=True)
            self._proceso = subprocess.Popen([
                exe, f"--remote-debugging-port={PUERTO_CHROME}", "--remote-debugging-address=127.0.0.1",
                f"--user-data-dir={PERFIL_CHROME}", "--no-first-run", "--no-default-browser-check",
                "--start-maximized", "about:blank"])
            for _ in range(60):  # hasta 15 s para que Chrome abra el puerto
                if puerto_abierto(PUERTO_CHROME):
                    break
                time.sleep(0.25)
            else:
                raise TimeoutError("Chrome no habilitó la conexión: puede haber otra ventana de Chrome abierta "
                                   "con el perfil de VUR (ciérrela) o una política del equipo lo impide")
        opciones = webdriver.ChromeOptions()
        opciones.debugger_address = f"127.0.0.1:{PUERTO_CHROME}"
        self.driver = webdriver.Chrome(options=opciones)
        if ya_abierto:
            self.driver.switch_to.new_window("tab")  # pestaña propia: no se tocan las del usuario
            self.log("Conectado al Chrome de VUR que ya estaba abierto (pestaña nueva).")
        else:
            self.log("Chrome abierto en modo normal (sin la barra de software de prueba).")

    def _iniciar_modo_prueba(self):
        opciones = webdriver.ChromeOptions()
        opciones.add_argument(f"--user-data-dir={PERFIL_CHROME}")
        opciones.add_argument("--start-maximized")
        opciones.set_capability("unhandledPromptBehavior", "accept")
        # Mantiene activo el administrador de contraseñas de Chrome en este perfil, para que
        # rellene el usuario y la clave si el usuario decide guardarlos en ese perfil.
        opciones.add_experimental_option("prefs", {
            "credentials_enable_service": True,
            "profile.password_manager_enabled": True,
        })
        self.driver = webdriver.Chrome(options=opciones)

    def sesion_vigente(self):
        """Recarga la página de inicio (renueva la sesión) y revisa que VUR no pida ingresar.
        No gasta cupo: no consulta ningún servicio."""
        try:
            self.abrir_inicio()
            url = (self.driver.current_url or "").lower()
        except WebDriverException:
            return False
        self.renovada = datetime.now()
        if "siteminder" in url or "login" in url:
            self.notificar("vencida")
            return False
        return True

    def nueva_ejecucion(self):
        """Al reutilizar la sesión en otro proceso: memoria y contadores desde cero
        (los datos de VUR pueden haber cambiado desde el proceso anterior)."""
        self._cache.clear()
        self._precargadas.clear()
        self.consultas = self.consultas_cache = 0
        self.paralelo = CONSULTAS_PARALELAS

    def cerrar_navegador(self):
        if getattr(self, "modo", "") == "conector":   # la pestaña es del usuario: no se cierra nada
            self.driver = None
            self.notificar("cerrada")
            return
        if self.driver:
            try:
                if getattr(self, "modo", "prueba") == "normal" and not getattr(self, "_proceso", None):
                    # Chrome lo había abierto el usuario: solo se suelta la conexión, Chrome sigue abierto.
                    self.driver.service.stop()
                else:
                    self.driver.quit()
            except WebDriverException:
                pass
            self.driver = None
        proceso = getattr(self, "_proceso", None)
        if proceso:
            try:
                proceso.terminate()  # Chrome normal que abrió el programa
            except OSError:
                pass
            self._proceso = None
        self.notificar("cerrada")

    def vivo(self):
        if not self.driver:
            if CONECTOR.conectado() and getattr(self, "modo", "") == "conector":
                self.driver = CONECTOR   # el usuario volvió a abrir la pestaña de VUR
                return True
            return False
        try:
            _ = self.driver.window_handles
            return True
        except (InvalidSessionIdException, NoSuchWindowException, WebDriverException):
            return False

    def abrir_inicio(self):
        self.driver.switch_to.default_content()
        self.driver.get(URL_INICIO)

    def cerrar_alerta(self):
        try:
            self.driver.switch_to.alert.accept()
        except (NoAlertPresentException, WebDriverException):
            pass

    def recuperar(self):
        if not self.vivo():
            raise NavegadorCerrado("El navegador se cerró o perdió la sesión de Selenium.")
        self.cerrar_alerta()

    # --- Servicios JSON ------------------------------------------------------

    def _asegurar_origen(self):
        """fetch() necesita estar en una página de www.vur.gov.co para enviar la sesión."""
        url = (self.driver.current_url or "").lower()
        if "siteminder" in url or "login" in url:
            self.notificar("vencida")
            raise SesionExpirada("VUR muestra la página de inicio de sesión.")
        if "vur.gov.co" not in url:
            self.abrir_inicio()

    def api_get(self, ruta):
        """Consulta un servicio; si la sesión parece vencida, recarga el inicio y reintenta una vez.

        Se comprobó en VUR que volver a cargar inicio.jsf renueva la sesión de
        los servicios sin pedir usuario y contraseña de nuevo.

        Las respuestas con datos se guardan en memoria durante la ejecución:
        varias matrículas comparten matrices (p. ej. tres de El Retiro suben
        por 017-81855, 017-63800 y 017-7991), y un reintento no vuelve a gastar
        cupo en los folios ya consultados. Las respuestas vacías no se guardan,
        para que un fallo temporal de VUR pueda reintentarse.
        """
        if ruta in self._cache:
            if ruta in self._precargadas:
                self._precargadas.discard(ruta)   # ya se contó como consulta al pedirla en paralelo
            else:
                self.consultas_cache += 1
            return self._cache[ruta]
        try:
            datos = self._api_get(ruta)
        except SesionExpirada:
            self.log("Sesión de VUR inactiva; recargando la página de inicio...")
            self.abrir_inicio()
            datos = self._api_get(ruta)
        if datos:
            self._cache[ruta] = datos
        return datos

    def _api_get(self, ruta):
        self._asegurar_origen()
        try:
            r = self.driver.execute_async_script(JS_FETCH, URL_API + ruta)
        except JavascriptException as e:
            raise ErrorVUR(f"Error de JavaScript: {mensaje_corto(e)}") from e
        self.consultas += 1
        return self._interpretar(r)

    def _interpretar(self, r):
        """Valida una respuesta de fetch() y devuelve los datos (o lanza la excepción que corresponda)."""
        if not r or r.get("error"):
            raise ErrorVUR(f"Fallo de red: {(r or {}).get('error')}")
        destino = (r.get("url") or "").lower()
        if "siteminder" in destino or "login" in destino or "json" not in r.get("tipo", ""):
            self.notificar("vencida")
            raise SesionExpirada("La sesión de VUR no está activa (respuesta de inicio de sesión).")
        if r["status"] != 200:
            raise ErrorVUR(f"VUR respondió HTTP {r['status']}")
        datos = json.loads(r["texto"] or "null")
        primero = datos[0] if isinstance(datos, list) and datos else datos
        if isinstance(primero, dict) and primero.get("estado") == -9999:
            self.notificar("limite")
            raise LimiteDiario("VUR: el usuario excedió el número de peticiones por día.")
        self.notificar("activa")
        return datos

    def precargar(self, rutas):
        """Pide varias rutas a la vez y guarda en memoria las que respondan bien.

        Cualquier problema (red, sesión, respuesta rara) desactiva el modo paralelo para el
        resto del proceso; las rutas que falten se piden después de a una, como siempre.
        El cupo diario agotado sí detiene el proceso.
        """
        rutas = [r for r in dict.fromkeys(rutas) if r not in self._cache]
        if self.paralelo <= 1 or len(rutas) < 2:
            return
        self._asegurar_origen()
        try:
            respuestas = self.driver.execute_async_script(JS_FETCH_VARIOS, [URL_API + r for r in rutas],
                                                          self.paralelo)
        except (JavascriptException, TimeoutException) as e:
            self.paralelo = 1
            self.log(f"Consultas en paralelo desactivadas ({type(e).__name__}); se sigue de a una.")
            return
        for ruta, r in zip(rutas, respuestas or []):
            self.consultas += 1
            try:
                datos = self._interpretar(r)
            except LimiteDiario:
                raise
            except (ErrorVUR, SesionExpirada, ValueError) as e:
                self.paralelo = 1
                self.log(f"Consultas en paralelo desactivadas ({type(e).__name__}); se sigue de a una.")
                continue
            if datos:
                self._cache[ruta] = datos
                self._precargadas.add(ruta)

    def datos_basicos(self, circulo, numero):
        return self.api_get(f"datosBasicos/{TIPO_CONSULTA}/{circulo}-{numero}") or None  # {} = no existe

    def estado_juridico(self, circulo, numero):
        return self.api_get(f"estadoJuridico/{TIPO_CONSULTA}/{circulo}-{numero}") or None


ERRORES_RECUPERABLES = (ErrorVUR, TimeoutException, WebDriverException, json.JSONDecodeError)

# ---------------------------------------------------------------------------
# Identidad visual (Manual de Identidad Visual Gobernación de Antioquia 2026)
# ---------------------------------------------------------------------------
# Colores primarios del manual: verde #018D38, verde oscuro #0B5640, blanco y
# verde menta #3AF9A2 (solo piezas digitales). Secundarios: azul #3561AB,
# naranja #F28E18, morado #8B4A97. Tipografía institucional: Poppins (si no
# está instalada en el equipo se usa Segoe UI).
# El logo NO se dibuja en el código: es el PNG oficial del portal antioquia.gov.co
# (sin su margen transparente), guardado en RECURSOS al final de este archivo.
# El manual pide mínimo 150 x 67 px en pantalla, sobre fondo blanco sin
# contenedor (o contenedor blanco sobre color) y con área de protección libre.
# Por eso el encabezado es blanco y el logo va directamente sobre él.

COLOR = {
    "verde": "#018D38",
    "verde_oscuro": "#0B5640",
    "menta": "#3AF9A2",
    "blanco": "#FFFFFF",
    "azul": "#3561AB",
    "naranja": "#F28E18",
    "morado": "#8B4A97",
    "fondo": "#F3F6F4",       # neutro de trabajo con leve tinte verde
    "linea": "#D5DED9",
    "texto": "#1C2723",
    "texto_suave": "#5B6B64",
    "rojo": "#B3261E",        # solo para errores (color semántico, no institucional)
}

TITULO_APLICATIVO = "Consulta de valorización en VUR"
SECRETARIA = "Secretaría de Infraestructura"
DEPENDENCIA = "Dirección Administrativa y Financiera"
CREDITO = "Desarrollado por Alexander Gómez A."

CARPETA_APP = Path(__file__).resolve().parent
# Instalación: VUR_valorizacion\vur_valorizacion.py con consultas\, historico\, datos\ y
# respaldos\ al lado. (Versiones anteriores lo tenían dentro de una carpeta "programa".)
CARPETA_RAIZ = CARPETA_APP.parent if CARPETA_APP.name.lower() == "programa" else CARPETA_APP
CARPETA_CONSULTAS = CARPETA_RAIZ / "consultas" if (CARPETA_RAIZ / "consultas").is_dir() else CARPETA_APP
# Histórico de consultas. Hoy es una carpeta local; para compartirlo entre funcionarios
# (carpeta de red o nube) basta con definir la variable de entorno VUR_HISTORICO con
# la nueva ruta, sin cambiar el código.
CARPETA_HISTORICO = Path(os.environ["VUR_HISTORICO"]) if os.environ.get("VUR_HISTORICO") else CARPETA_RAIZ / "historico"

# Carpeta de trabajo de cada usuario (consultas, histórico, datos, respaldos). Se elige
# la primera vez que se abre el programa (o la elige el instalador) y se guarda en
# %APPDATA%\VUR_Valorizacion\config.json; desde entonces es la carpeta del aplicativo.
ARCHIVO_CONFIG = Path(os.environ.get("APPDATA") or Path.home()) / "VUR_Valorizacion" / "config.json"
SUBCARPETAS_TRABAJO = ("consultas", "datos", "historico", "respaldos")


def leer_carpeta_trabajo():
    try:
        carpeta = json.loads(ARCHIVO_CONFIG.read_text(encoding="utf-8-sig")).get("carpeta")  # el instalador escribe con BOM
        return Path(carpeta) if carpeta else None
    except (OSError, ValueError):
        return None


def aplicar_carpeta_trabajo(carpeta, guardar=False):
    """Crea las subcarpetas, (opcional) guarda la elección y la usa desde ese momento."""
    global CARPETA_CONSULTAS, CARPETA_HISTORICO
    carpeta = Path(carpeta)
    for sub in SUBCARPETAS_TRABAJO:
        (carpeta / sub).mkdir(parents=True, exist_ok=True)
    if guardar:
        ARCHIVO_CONFIG.parent.mkdir(parents=True, exist_ok=True)
        ARCHIVO_CONFIG.write_text(json.dumps({"carpeta": str(carpeta), "elegida": f"{datetime.now():%Y-%m-%d %H:%M}",
                                              "version": VERSION_APLICATIVO}, ensure_ascii=False, indent=2),
                                  encoding="utf-8")
    CARPETA_CONSULTAS = carpeta / "consultas"
    if not os.environ.get("VUR_HISTORICO"):
        CARPETA_HISTORICO = carpeta / "historico"
    return carpeta


def primer_inicio(raiz):
    """Primera vez en este usuario de Windows: pide la carpeta de trabajo y la crea."""
    carpeta = leer_carpeta_trabajo()
    if carpeta and carpeta.is_dir():
        return aplicar_carpeta_trabajo(carpeta)
    messagebox.showinfo(
        "Bienvenido", "Es la primera vez que abre el programa en este usuario.\n\n"
        "Elija la carpeta donde quiere trabajar. Allí se crearán:\n"
        "  consultas  (Excel de matrículas y resultados)\n  historico  (consultas anteriores)\n"
        "  datos  y  respaldos\n\nSi no elige ninguna, se usará la carpeta del programa:\n"
        f"{CARPETA_RAIZ}", parent=raiz)
    elegida = filedialog.askdirectory(title="Carpeta de trabajo del aplicativo VUR", initialdir=str(CARPETA_RAIZ),
                                      mustexist=False, parent=raiz)
    try:
        return aplicar_carpeta_trabajo(Path(elegida) if elegida else CARPETA_RAIZ, guardar=True)
    except OSError as e:
        messagebox.showwarning("Carpeta de trabajo", f"No se pudo usar esa carpeta ({type(e).__name__}: {e}).\n"
                               f"Se usará {CARPETA_RAIZ}.", parent=raiz)
        return aplicar_carpeta_trabajo(CARPETA_RAIZ, guardar=True)
ARCHIVO_REGISTRO = CARPETA_USUARIO / "registro_proceso.log"  # copia del "Registro del proceso"
CARPETA_RECURSOS = CARPETA_USUARIO / "recursos"  # logo, icono y Poppins (licencia SIL OFL 1.1) recreados aquí


def cargar_fuentes_privadas():
    """Registra Poppins solo para este programa (Windows), sin instalarla en el equipo.

    Debe llamarse antes de crear la ventana de Tk. En otros sistemas, o si
    faltan los archivos, la interfaz usa Segoe UI / Helvetica.
    """
    import sys
    if sys.platform != "win32" or not CARPETA_RECURSOS.is_dir():
        return 0
    import ctypes
    FR_PRIVATE = 0x10
    cargadas = 0
    for ttf in CARPETA_RECURSOS.glob("*.ttf"):
        cargadas += bool(ctypes.windll.gdi32.AddFontResourceExW(str(ttf), FR_PRIVATE, 0))
    return cargadas


def preparar_recursos():
    """Recrea logo, icono y fuentes (guardados al final de este archivo) si faltan o cambiaron."""
    import base64
    import hashlib
    try:
        CARPETA_RECURSOS.mkdir(parents=True, exist_ok=True)
        for nombre, texto in RECURSOS.items():
            datos = base64.b64decode("".join(texto.split()))
            destino = CARPETA_RECURSOS / nombre
            if not destino.exists() or hashlib.sha256(destino.read_bytes()).digest() != hashlib.sha256(datos).digest():
                destino.write_bytes(datos)
        return CARPETA_RECURSOS
    except OSError:
        return None  # sin recursos: la interfaz usa texto y Segoe UI


# Estado -> (etiqueta corta del contador, color del texto, color de fondo de fila)
ESTILO_ESTADO = {
    "GRAVADA": ("Gravadas", "#A3570A", "#FDEBD3"),  # naranja institucional oscurecido para texto legible
    "GRAVAMEN CANCELADO": ("Canceladas", COLOR["azul"], "#E1E9F6"),
    "NO GRAVADA": ("No gravadas", COLOR["verde"], "#E3F4EA"),
    ESTADO_INCOMPLETO: ("Incompletas", COLOR["morado"], "#EFE4F2"),
    "SIN DATOS EN VUR": ("Sin datos", COLOR["texto_suave"], "#ECEFED"),
    "ERROR": ("Error", COLOR["rojo"], "#F8E1DF"),
    ESTADO_FOLIO_NO_ACTIVO: ("No activos", "#4A5651", "#E4E8E6"),
    ESTADO_TRASLADO: ("Traslados", "#8A1C5B", "#F6E3EE"),
}


CONCLUSIONES = {
    # Redacción pedida por el área (12/11/2026): el programa no juzga si está pagada; informa que
    # se valorizó, si se canceló y a quién, y los profesionales deciden el paz y salvo.
    "GRAVADA": "VALORIZADA ({tipo})",
    "GRAVAMEN CANCELADO": "VALORIZADA Y CANCELADA ({tipo})",
    "NO GRAVADA": "NO VALORIZADA (DEPARTAMENTAL NI INVIAS)",
    ESTADO_INCOMPLETO: "SIN DETERMINAR: FALTÓ REVISAR MATRICES (puede estar valorizada)",
    "SIN DATOS EN VUR": "NO SE PUDO CONSULTAR (VUR SIN DATOS)",
    "ERROR": "NO SE PUDO CONSULTAR (ERROR)",
    ESTADO_FOLIO_NO_ACTIVO: "FOLIO NO ACTIVO: NO SE GENERA PAZ Y SALVO",
    ESTADO_TRASLADO: "TRASLADO DE CÍRCULO REGISTRAL: REVISAR A FONDO",
}


def conclusion(reg):
    """Frase concluyente de la primera columna del Excel."""
    estado = reg.get("Estado", "")
    ente = reg.get("Ente_Valorizacion") or ""
    invias = "INVIAS" in ente
    departamental = not invias or ENTE_DEPARTAMENTAL in ente or ENTE_DESCONOCIDO in ente
    tipo = "DEPARTAMENTAL E INVIAS" if invias and departamental else "INVIAS" if invias else "DEPARTAMENTAL"
    texto = CONCLUSIONES.get(estado, estado or "SIN RESULTADO").replace("{tipo}", tipo)
    folio, nivel = reg.get("Matricula_Con_Anotacion"), str(reg.get("Nivel_Matriz", "")).strip()
    if folio and estado in ("GRAVADA", "GRAVAMEN CANCELADO"):
        texto += (" · anotación en la misma matrícula" if nivel in ("", "0")
                  else f" · anotación en la matriz {folio} (nivel {nivel})")
    if invias and estado in ("GRAVADA", "GRAVAMEN CANCELADO"):
        texto += " · paz y salvo INVIAS (otro tipo)"
    if estado == ESTADO_TRASLADO:
        actual = reg.get("Traslado_Circulo") or ""
        destino = re.search(r"matrícula actual (\S+(?: o \S+)?)", actual)
        texto += f" · matrícula actual {destino.group(1)}" if destino else " · matrícula actual: buscarla en VUR"
        if reg.get("Resultado_Matricula_Actual"):
            texto += f" ({reg['Resultado_Matricula_Actual'].split(': ', 1)[-1].split(' · ')[0]})"
    if estado in (ESTADO_FOLIO_NO_ACTIVO, ESTADO_TRASLADO) and reg.get("Detalle_Valorizacion"):
        cerrado = reg.get("Valorizacion_Folio_Cerrado") or ""
        texto += (" · SUS ANOTACIONES REGISTRAN VALORIZACIÓN " + tipo
                  + (" Y CANCELACIÓN" if cerrado == "GRAVAMEN CANCELADO" else "") + " (ver detalle)")
    otros = reg.get("Valorizacion_Otros_Entes") or ""
    if otros:
        texto += " · además hay valorización municipal (informativa)"
    if reg.get("Confiabilidad") == CONFIABILIDAD_REVISAR and estado != ESTADO_TRASLADO:
        texto += " · REQUIERE REVISIÓN MANUAL"
    return texto


TEXTOS_LARGOS = {"Observaciones", "Cadena_Revisada", "Detalle_Valorizacion", "Notas_Proceso",
                 "Proyectos_Municipio", "Afectaciones_Valorizacion"}


def formato_duracion(segundos):
    """3725 -> '1 h 02 min'; 125 -> '2 min 05 s'; 42 -> '42 s'."""
    segundos = int(max(segundos, 0))
    h, resto = divmod(segundos, 3600)
    m, s_ = divmod(resto, 60)
    if h:
        return f"{h} h {m:02d} min"
    return f"{m} min {s_:02d} s" if m else f"{s_} s"


def resumen_tiempo(inicio, hechas, total, fin=None):
    """Texto del indicador de tiempo: transcurrido, promedio por matrícula y tiempo restante estimado."""
    ahora = fin or datetime.now()
    transcurrido = (ahora - inicio).total_seconds()
    partes = [("Duración " if fin else "Tiempo ") + formato_duracion(transcurrido)]
    if hechas:
        promedio = transcurrido / hechas
        partes.append(f"{promedio:.1f} s por matrícula".replace(".", ","))
        if not fin and total > hechas:
            partes.append(f"faltan ~{formato_duracion(promedio * (total - hechas))}")
    return " · ".join(partes)


def exportar_excel(registros, ruta, duracion=""):
    """Escribe el Excel de resultados con encabezado institucional.

    Todas las celdas se escriben como texto o número, nunca como fórmula: un
    texto de VUR que empiece por "=" no se ejecuta al abrir el archivo.
    """
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Font, PatternFill
    from openpyxl.utils import get_column_letter

    wb = Workbook()
    ws = wb.active
    ws.title = "Resultados"
    ws.append(COLUMNAS_EXCEL)
    for reg in registros:
        reg = dict(reg, Resultado=conclusion(reg))
        ws.append([reg.get(c, "") for c in COLUMNAS_EXCEL])
    for fila in ws.iter_rows(min_row=2):
        for celda in fila:
            if isinstance(celda.value, str) and celda.value.startswith("="):
                celda.data_type = "s"
    encabezado = PatternFill("solid", fgColor=COLOR["verde_oscuro"][1:])
    for celda in ws[1]:
        celda.fill = encabezado
        celda.font = Font(bold=True, color="FFFFFF")
        celda.alignment = Alignment(vertical="center", wrap_text=True)
    anchos = {"Observaciones": 80, "Cadena_Revisada": 60, "Detalle_Valorizacion": 50,
              "Propietarios_Actuales": 45, "Propietario_Gravado": 40, "Notas_Proceso": 50,
              "Proyectos_Municipio": 45, "Motivos_Revision": 55, "Afectaciones_Valorizacion": 60,
              "Resultado": 46, "Estado": 22, "Propietario": 28, "Municipio": 18, "Direccion_Inmueble": 30,
              "Tipo_Predio": 16, "Participacion_Propietarios": 40}
    for i, col in enumerate(COLUMNAS_EXCEL, 1):
        ws.column_dimensions[get_column_letter(i)].width = anchos.get(col, max(12, len(col) + 2))
        # Los textos largos (anotaciones completas, cadena...) no se ajustan: harían filas
        # gigantes. Se leen al seleccionar la celda o en la ventana de detalle del programa.
        ajustar = col in anchos and col not in TEXTOS_LARGOS
        for celda in ws.iter_cols(min_col=i, max_col=i, min_row=2):
            for c in celda:
                c.alignment = Alignment(wrap_text=ajustar, vertical="top")
    ws.freeze_panes = "C2"
    ws.auto_filter.ref = ws.dimensions
    col_estado = COLUMNAS_EXCEL.index("Estado") + 1
    col_resultado = COLUMNAS_EXCEL.index("Resultado") + 1
    for fila in range(2, ws.max_row + 1):
        estilo = ESTILO_ESTADO.get(ws.cell(row=fila, column=col_estado).value)
        if estilo:
            for col in (col_estado, col_resultado):  # el resultado lleva el color de su estado
                celda = ws.cell(row=fila, column=col)
                celda.fill = PatternFill("solid", fgColor=estilo[2][1:])
                celda.font = Font(bold=True, color=estilo[1][1:])
    # Columnas de detalle: agrupadas y ocultas (se despliegan con el botón [+]).
    primera = get_column_letter(len(COLUMNAS_VISIBLES) + 1)
    ultima = get_column_letter(len(COLUMNAS_EXCEL))
    ws.column_dimensions.group(primera, ultima, hidden=True, outline_level=1)
    col_conf = COLUMNAS_EXCEL.index("Confiabilidad") + 1
    for fila in range(2, ws.max_row + 1):
        celda = ws.cell(row=fila, column=col_conf)
        if celda.value == CONFIABILIDAD_REVISAR:
            celda.fill = PatternFill("solid", fgColor="FDEBD3")
            celda.font = Font(bold=True, color="A3570A")
        elif celda.value == CONFIABILIDAD_ALTA:
            celda.font = Font(bold=True, color=COLOR["verde"][1:])
    _hoja_resumen(wb, registros, duracion)
    _hoja_revision(wb, registros)
    wb.save(ruta)


def _hoja_resumen(wb, registros, duracion=""):
    """Hoja 'Resumen': totales por estado y lista de lo que debe revisar el profesional."""
    from collections import Counter
    from openpyxl.styles import Alignment, Font, PatternFill

    ws = wb.create_sheet("Resumen")  # 2.ª hoja: "Resultados" sigue siendo la primera para otros programas
    wb.active = wb.index(ws)          # pero el archivo abre en el resumen
    titulo = Font(bold=True, size=13, color=COLOR["verde_oscuro"][1:])
    negrita = Font(bold=True)
    encabezado = PatternFill("solid", fgColor=COLOR["verde_oscuro"][1:])
    ws.append([f"{TITULO_APLICATIVO} - {SECRETARIA}"])
    ws["A1"].font = titulo
    ws.append([DEPENDENCIA])
    ws.append(["Generado", f"{datetime.now():%d/%m/%Y %H:%M}"])
    ws.append(["Versión del programa", VERSION_APLICATIVO])
    if duracion:
        ws.append(["Tiempo del proceso", duracion])
    ws.append(["Matrículas en el archivo", len(registros)])
    ws.append([])
    ws.append(["Estado", "Cantidad"])
    for celda in ws[ws.max_row]:
        celda.fill, celda.font = encabezado, Font(bold=True, color="FFFFFF")
    conteo = Counter(r.get("Estado", "") for r in registros)
    for estado in list(ESTILO_ESTADO) + sorted(e for e in conteo if e not in ESTILO_ESTADO):
        if conteo.get(estado):
            ws.append([estado or "(sin estado)", conteo[estado]])
            estilo = ESTILO_ESTADO.get(estado)
            if estilo:
                ws.cell(ws.max_row, 1).font = Font(bold=True, color=estilo[1][1:])
    revisar = [r for r in registros if r.get("Confiabilidad") == CONFIABILIDAD_REVISAR]
    ws.append(["Requieren revisión del profesional", len(revisar)])
    ws.cell(ws.max_row, 1).font = negrita
    if revisar:
        ws.append([])
        ws.append(["Matrícula", "Municipio", "Estado", "Por qué revisar"])
        for celda in ws[ws.max_row]:
            celda.fill, celda.font = encabezado, Font(bold=True, color="FFFFFF")
        for r in revisar:
            ws.append([r.get("Matricula_Limpia", ""), r.get("Municipio", ""), r.get("Estado", ""),
                       r.get("Motivos_Revision", "")])
            ws.cell(ws.max_row, 4).alignment = Alignment(wrap_text=True, vertical="top")
    for fila in ws.iter_rows():
        for celda in fila:
            if isinstance(celda.value, str) and celda.value.startswith("="):
                celda.data_type = "s"
    for col, ancho in zip("ABCD", (34, 22, 30, 90)):
        ws.column_dimensions[col].width = ancho


COLUMNAS_REVISION = [  # (columna de resultados o None, encabezado, ancho)
    ("Matricula_Limpia", "Matrícula", 14), ("Municipio", "Municipio", 16), ("Direccion_Inmueble", "Dirección", 28),
    ("Resultado", "Resultado", 40),
    ("Motivos_Revision", "Por qué revisar", 45), ("Ente_Valorizacion", "Ente", 14),
    ("Matricula_Con_Anotacion", "Folio con la anotación", 14), ("Nivel_Matriz", "Nivel de matriz", 8),
    ("Matricula_Cancelacion", "Folio de la cancelación", 14),
    ("Detalle_Valorizacion", "Anotación de valorización", 60),
    ("Valorizacion_Otros_Entes", "Valorización de otros entes (informativa)", 45),
    ("Propietario_Gravado", "Propietario gravado", 35), ("Propietarios_Actuales", "Propietarios actuales", 35),
    ("Participacion_Propietarios", "Participación (%)", 30),
    (None, "Veredicto del revisor", 14), (None, "Observación del revisor", 45),
    (None, "Revisado por", 18), (None, "Fecha de revisión", 12),
]
VEREDICTOS = ("Correcto", "Incorrecto", "Duda")


def _hoja_revision(wb, registros):
    """Hoja 'Para revisión': lo que el profesional necesita para revisar sin abrir VUR, y
    columnas para su veredicto (lista Correcto / Incorrecto / Duda) y su observación."""
    from openpyxl.styles import Alignment, Font, PatternFill
    from openpyxl.utils import get_column_letter
    from openpyxl.worksheet.datavalidation import DataValidation

    revisar = [r for r in registros if r.get("Confiabilidad") == CONFIABILIDAD_REVISAR]
    if not revisar:
        return
    ws = wb.create_sheet("Para revisión")
    ws.append([titulo for _, titulo, _ in COLUMNAS_REVISION])
    fondo = PatternFill("solid", fgColor=COLOR["verde_oscuro"][1:])
    fondo_revisor = PatternFill("solid", fgColor="A3570A")
    for celda, (campo, _, _) in zip(ws[1], COLUMNAS_REVISION):
        celda.fill = fondo if campo else fondo_revisor
        celda.font = Font(bold=True, color="FFFFFF")
        celda.alignment = Alignment(wrap_text=True, vertical="center")
    for r in revisar:
        r = dict(r, Resultado=conclusion(r))
        ws.append([str(r.get(campo, "") or "") if campo else "" for campo, _, _ in COLUMNAS_REVISION])
    for i, (campo, _, ancho) in enumerate(COLUMNAS_REVISION, 1):
        ws.column_dimensions[get_column_letter(i)].width = ancho
        for (celda,) in ws.iter_rows(min_row=2, min_col=i, max_col=i):
            if isinstance(celda.value, str) and celda.value.startswith("="):
                celda.data_type = "s"
            celda.alignment = Alignment(wrap_text=campo not in TEXTOS_LARGOS, vertical="top")
            if not campo:
                celda.fill = PatternFill("solid", fgColor="FDF3E6")
    col = get_column_letter([t for _, t, _ in COLUMNAS_REVISION].index("Veredicto del revisor") + 1)
    lista = DataValidation(type="list", formula1='"' + ",".join(VEREDICTOS) + '"', allow_blank=True,
                           showErrorMessage=True, errorTitle="Veredicto",
                           error="Elija Correcto, Incorrecto o Duda.")
    lista.add(f"{col}2:{col}{ws.max_row}")
    ws.add_data_validation(lista)
    ws.freeze_panes = "B2"
    ws.auto_filter.ref = ws.dimensions


# ---------------------------------------------------------------------------
# Comparación de dos Excel de resultados
# ---------------------------------------------------------------------------

CAMPOS_COMPARADOS = [  # (columna, nombre para el usuario)
    ("Estado", "Estado"), ("Confiabilidad", "Confiabilidad"), ("Municipio", "Municipio"),
    ("Matricula_Con_Anotacion", "Folio con la anotación"), ("Nivel_Matriz", "Nivel de matriz"),
    ("Propietario_Gravado", "Propietario gravado"), ("Matricula_Cancelacion", "Folio de la cancelación"),
    ("Afectaciones_Valorizacion", "Afectaciones"), ("Folios_Revisados", "Folios revisados"),
    ("Propietarios_Actuales", "Propietarios actuales"),
]


def _leer_resultados(ruta):
    """Lee la hoja 'Resultados' (o la primera) de un Excel generado por el programa."""
    # "with" cierra el archivo al terminar: en Windows un Excel abierto queda bloqueado para otros programas.
    with pd.ExcelFile(ruta) as libro:
        hoja = "Resultados" if "Resultados" in libro.sheet_names else 0
        df = pd.read_excel(libro, sheet_name=hoja, dtype=str).fillna("")
    if "Matricula_Limpia" not in df.columns:
        raise ValueError(f"{Path(ruta).name} no parece un Excel de resultados del programa "
                         "(no tiene la columna Matricula_Limpia).")
    return {fila["Matricula_Limpia"].strip(): fila for fila in df.to_dict("records") if fila["Matricula_Limpia"].strip()}


def _anotaciones_en_cadena(texto):
    """Total de anotaciones que dice la columna Cadena_Revisada ('..., 13 anotaciones: ...')."""
    return sum(int(n) for n in re.findall(r"(\d+) anotaciones", texto or ""))


def _explicar_cambio(antes, ahora):
    """Causa probable de que una matrícula cambie entre dos consultas (es una pista, no una certeza)."""
    causas = []
    if antes.get("Estado") in ("SIN DATOS EN VUR", "ERROR", ESTADO_INCOMPLETO):
        causas.append("la consulta anterior no fue completa (sin datos, error o matrices sin respuesta)")
    if ahora.get("Estado") in ("SIN DATOS EN VUR", "ERROR", ESTADO_INCOMPLETO):
        causas.append("la consulta nueva no fue completa: repetirla")
    n_antes, n_ahora = _anotaciones_en_cadena(antes.get("Cadena_Revisada")), _anotaciones_en_cadena(ahora.get("Cadena_Revisada"))
    if n_antes and n_ahora and n_antes != n_ahora:
        causas.append(f"VUR muestra otra cantidad de anotaciones ({n_antes} -> {n_ahora}): hubo inscripciones nuevas")
    v_antes, v_ahora = antes.get("Version_Aplicativo", ""), ahora.get("Version_Aplicativo", "")
    if v_antes != v_ahora:
        causas.append(f"cambiaron las reglas del programa (versión {v_antes or 'anterior a 2026.10.23'} -> {v_ahora or '?'})")
    return "; ".join(causas) or "sin causa evidente: revisar manualmente en VUR"


def comparar_resultados(ruta_antes, ruta_ahora, ruta_salida):
    """Compara dos Excel de resultados y escribe un Excel con las diferencias.

    Devuelve un resumen (dict). Si los archivos no comparten ninguna matrícula,
    lanza ValueError: casi siempre significa que son de lotes distintos.
    """
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Font, PatternFill

    antes, ahora = _leer_resultados(ruta_antes), _leer_resultados(ruta_ahora)
    comunes = [m for m in ahora if m in antes]
    if not comunes:
        raise ValueError("Los dos archivos no tienen ninguna matrícula en común: probablemente son de lotes "
                         "distintos. Elija el resultado anterior del mismo Excel de matrículas.")
    cambios, detalle = [], []
    for m in comunes:
        a, b = antes[m], ahora[m]
        campos = [(col, nombre) for col, nombre in CAMPOS_COMPARADOS
                  if col in a and col in b  # una columna nueva en una sola versión no es un cambio
                  and str(a[col]).strip() != str(b[col]).strip()]
        if not campos:
            continue
        cambios.append([m, b.get("Municipio") or a.get("Municipio", ""), a.get("Estado", ""), b.get("Estado", ""),
                        a.get("Confiabilidad", ""), b.get("Confiabilidad", ""), ", ".join(n for _, n in campos),
                        _explicar_cambio(a, b), b.get("Motivos_Revision", "")])
        for col, nombre in campos:
            detalle.append([m, nombre, a.get(col) or "(vacío)", b.get(col) or "(vacío)"])
    solo_antes = [m for m in antes if m not in ahora]
    solo_ahora = [m for m in ahora if m not in antes]
    cambio_estado = sum(1 for c in cambios if c[2] != c[3])
    resumen = {"comunes": len(comunes), "iguales": len(comunes) - len(cambios), "con_cambios": len(cambios),
               "cambio_estado": cambio_estado, "solo_antes": len(solo_antes), "solo_ahora": len(solo_ahora)}

    wb = Workbook()
    ws = wb.active
    ws.title = "Resumen"
    enc = PatternFill("solid", fgColor=COLOR["verde_oscuro"][1:])
    blanco = Font(bold=True, color="FFFFFF")
    ws.append(["Comparación de resultados VUR"])
    ws["A1"].font = Font(bold=True, size=13, color=COLOR["verde_oscuro"][1:])
    for fila in (["Resultado anterior", Path(ruta_antes).name], ["Resultado nuevo", Path(ruta_ahora).name],
                 ["Generado", f"{datetime.now():%d/%m/%Y %H:%M}  (versión {VERSION_APLICATIVO})"], [],
                 ["Matrículas en ambos archivos", resumen["comunes"]], ["Sin ningún cambio", resumen["iguales"]],
                 ["Con algún cambio", resumen["con_cambios"]], ["   de ellas, cambió el estado", cambio_estado],
                 ["Solo en el anterior", resumen["solo_antes"]], ["Solo en el nuevo", resumen["solo_ahora"]]):
        ws.append(fila)
    if solo_antes or solo_ahora:
        ws.append([])
        ws.append(["Solo en el anterior", ", ".join(solo_antes) or "—"])
        ws.append(["Solo en el nuevo", ", ".join(solo_ahora) or "—"])
    ws.column_dimensions["A"].width, ws.column_dimensions["B"].width = 34, 70

    def hoja(titulo, columnas, filas, anchos):
        h = wb.create_sheet(titulo)
        h.append(columnas)
        for celda in h[1]:
            celda.fill, celda.font = enc, blanco
        for f in filas:
            h.append([recortar(str(x)) for x in f])
        for i, ancho in enumerate(anchos):
            h.column_dimensions[chr(65 + i)].width = ancho
            for celda in h.iter_cols(min_col=i + 1, max_col=i + 1, min_row=2):
                for c in celda:
                    c.alignment = Alignment(wrap_text=True, vertical="top")
        h.freeze_panes = "B2"
        return h

    hc = hoja("Cambios", ["Matrícula", "Municipio", "Estado antes", "Estado ahora", "Confianza antes",
                          "Confianza ahora", "Qué cambió", "Causa probable", "Motivos de revisión (ahora)"],
              cambios, (14, 18, 22, 22, 12, 12, 34, 55, 55))
    for fila in hc.iter_rows(min_row=2):
        if fila[2].value != fila[3].value:
            for c in fila[2:4]:
                c.font = Font(bold=True, color="A3570A")
    hoja("Detalle", ["Matrícula", "Campo", "Antes", "Ahora"], detalle, (14, 22, 70, 70))
    for h in wb.worksheets:
        for fila in h.iter_rows():
            for celda in fila:
                if isinstance(celda.value, str) and celda.value.startswith("="):
                    celda.data_type = "s"
    wb.save(ruta_salida)
    return resumen


# ---------------------------------------------------------------------------
# Histórico de consultas (evita repetir en VUR matrículas ya consultadas)
# ---------------------------------------------------------------------------
# Estructura de la carpeta:
#   registros\AAAA-MM-DD_HHMMSS_usuario_equipo.jsonl  una línea JSON por consulta a VUR.
#        Cada sesión escribe SOLO su propio archivo y nunca modifica los de otros: así
#        varios funcionarios (o varias ventanas) pueden trabajar a la vez sin dañar nada.
#   Historico_consultas.xlsx  última consulta válida de cada matrícula, para leer y
#        filtrar. Se regenera al terminar cada proceso; no se edita a mano.

VIGENCIA_HISTORICO_DIAS = 30   # un resultado más antiguo se vuelve a consultar en VUR
ESTADOS_REUTILIZABLES = {"NO GRAVADA", "GRAVADA", "GRAVAMEN CANCELADO", ESTADO_FOLIO_NO_ACTIVO}
ESTADOS_VALIDOS = ESTADOS_REUTILIZABLES | {ESTADO_INCOMPLETO}


def _fecha_registro(reg):
    try:
        return datetime.strptime(str(reg.get("Fecha_Consulta", ""))[:19], "%Y-%m-%d %H:%M:%S")
    except ValueError:
        return None


def _prioridad(reg):
    """Orden para elegir el registro que representa a una matrícula: primero los
    resultados válidos (un ERROR de hoy no tapa un resultado bueno de ayer), luego el más reciente."""
    return (reg.get("Estado") in ESTADOS_VALIDOS, _fecha_registro(reg) or datetime.min)


def evaluar_historico(reg, ahora=None):
    """¿Se puede reutilizar este registro del histórico sin consultar VUR?

    Devuelve (True/False, explicación para el usuario). Solo se reutiliza si:
    se analizó con las reglas vigentes, el estado es definitivo, la confiabilidad
    es ALTA y la consulta tiene menos de VIGENCIA_HISTORICO_DIAS días.
    """
    if not reg:
        return False, ""
    fecha = _fecha_registro(reg)
    cuando = f"{fecha:%d/%m/%Y}" if fecha else "fecha desconocida"
    quien = reg.get("Funcionario") or "otro usuario"
    if reg.get("Version_Reglas") != VERSION_REGLAS:
        return False, f"consultada el {cuando} con reglas anteriores del programa; se consulta de nuevo"
    if reg.get("Estado") not in ESTADOS_REUTILIZABLES or reg.get("Confiabilidad") != CONFIABILIDAD_ALTA:
        return False, f"la consulta del {cuando} quedó en {reg.get('Estado')} / {reg.get('Confiabilidad')}; se consulta de nuevo"
    dias = ((ahora or datetime.now()) - fecha).days if fecha else 10**6
    if dias > VIGENCIA_HISTORICO_DIAS:
        return False, f"consultada hace {dias} días (vigencia {VIGENCIA_HISTORICO_DIAS}); se consulta de nuevo"
    hace = "hoy" if dias == 0 else f"hace {dias} día{'s' if dias != 1 else ''}"
    return True, f"consultada el {cuando} por {quien} ({hace})"


def _usuario_equipo():
    import getpass
    import platform
    try:
        usuario = getpass.getuser()
    except Exception:  # noqa: BLE001 - nunca debe impedir consultar
        usuario = "usuario"
    return usuario, os.environ.get("COMPUTERNAME") or platform.node() or "equipo"


class Historico:
    def __init__(self, carpeta=None, log=lambda m: None):
        self.carpeta = Path(carpeta or CARPETA_HISTORICO)  # se lee al crear: respeta la carpeta de trabajo
        self.dir_registros = self.carpeta / "registros"
        self.archivo_excel = self.carpeta / "Historico_consultas.xlsx"
        self.log = log
        self.ultimo = {}       # matrícula -> registro que la representa
        self.total_lineas = 0
        self._archivo_sesion = None
        self._lock = threading.Lock()

    def cargar(self):
        """Lee todos los registros. Las líneas dañadas se ignoran (y se avisa)."""
        self.ultimo, self.total_lineas, dañadas = {}, 0, 0
        if not self.dir_registros.is_dir():
            return 0
        for archivo in sorted(self.dir_registros.glob("*.jsonl")):
            try:
                lineas = archivo.read_text(encoding="utf-8").splitlines()
            except OSError as e:
                self.log(f"Histórico: no se pudo leer {archivo.name} ({type(e).__name__})")
                continue
            for linea in lineas:
                if not linea.strip():
                    continue
                try:
                    reg = json.loads(linea)
                except json.JSONDecodeError:
                    dañadas += 1
                    continue
                self._indexar(reg)
                self.total_lineas += 1
        if dañadas:
            self.log(f"Histórico: se ignoraron {dañadas} línea(s) dañadas")
        return len(self.ultimo)

    def _indexar(self, reg):
        m = reg.get("Matricula_Limpia")
        if m and (m not in self.ultimo or _prioridad(reg) >= _prioridad(self.ultimo[m])):
            self.ultimo[m] = reg

    def buscar(self, matricula):
        return self.ultimo.get(matricula)

    def agregar(self, registro):
        """Guarda una consulta hecha en VUR (se escribe en disco de inmediato)."""
        reg = {k: v for k, v in registro.items() if k != "Fuente"}
        reg["Version_Reglas"] = VERSION_REGLAS
        with self._lock:
            if self._archivo_sesion is None:
                usuario, equipo = _usuario_equipo()
                limpio = re.sub(r"[^A-Za-z0-9.-]+", "_", f"{usuario}_{equipo}")
                self.dir_registros.mkdir(parents=True, exist_ok=True)
                self._archivo_sesion = self.dir_registros / f"{datetime.now():%Y-%m-%d_%H%M%S}_{limpio}.jsonl"
            with open(self._archivo_sesion, "a", encoding="utf-8") as f:
                f.write(json.dumps(reg, ensure_ascii=False, default=str) + "\n")
            self._indexar(reg)
            self.total_lineas += 1

    def exportar_excel(self):
        """Regenera Historico_consultas.xlsx. Si está abierto en Excel, se avisa y se deja para después."""
        if not self.ultimo:
            return False
        regs = sorted(self.ultimo.values(), key=lambda r: r.get("Matricula_Limpia", ""))
        temporal = self.archivo_excel.with_name("~Historico_consultas_nuevo.xlsx")
        try:
            self.carpeta.mkdir(parents=True, exist_ok=True)
            exportar_excel([dict(r, Fuente="Histórico") for r in regs], temporal)
            os.replace(temporal, self.archivo_excel)
            return True
        except OSError as e:
            self.log(f"Histórico: no se pudo actualizar {self.archivo_excel.name} (¿está abierto en Excel?): "
                     f"{type(e).__name__}. Se actualizará en el próximo proceso.")
            try:
                temporal.unlink()
            except OSError:
                pass
            return False


# ---------------------------------------------------------------------------
# Interfaz Tkinter
# ---------------------------------------------------------------------------

COLUMNAS_TABLA = [  # (columna del registro, título, ancho)
    ("Matricula_Limpia", "Matrícula", 110),
    ("Municipio", "Municipio", 120),
    ("Estado", "Estado", 255),
    ("Confiabilidad", "Confianza", 100),
    ("Matricula_Con_Anotacion", "Folio hallado", 140),
    ("Nivel_Matriz", "Nivel", 60),
    ("Propietario_Gravado", "Propietario gravado", 200),
    ("Folios_Revisados", "Folios", 62),
    ("Fuente", "Fuente", 92),
]


def valores_tabla(reg):
    """Valores de una fila de la tabla; la fuente se muestra corta (el detalle va en el Excel)."""
    valores = []
    for col, _, _ in COLUMNAS_TABLA:
        valor = reg.get(col, "")
        if col == "Fuente" and str(valor).startswith("Histórico"):
            valor = "Histórico"
        valores.append(valor)
    return valores


# ---------------------------------------------------------------------------
# Componentes visuales con relieve (Tk puro, sin librerías adicionales)
# ---------------------------------------------------------------------------
# Tkinter no trae botones redondeados, sombras ni transparencias. Aquí se
# "pintan" píxel a píxel en una imagen (tk.PhotoImage): bordes suavizados
# (antialiasing), sombra difusa debajo y un brillo de 1 px arriba que da la
# sensación de volumen. Como Tk no mezcla transparencias entre widgets, cada
# componente recibe el color del fondo sobre el que va y la mezcla se calcula
# aquí. Las imágenes se guardan en caché: cada combinación se pinta una vez.

SOMBRA_RGB = (11, 40, 28)  # verde casi negro: la sombra conserva el tono institucional


def _rgb(color):
    color = color.lstrip("#")
    return tuple(int(color[i:i + 2], 16) for i in (0, 2, 4))


def _hex(rgb):
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(v + 0.5))) for v in rgb)


def _mezcla(a, b, t):
    return (a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t)


def mezclar(c1, c2, t):
    """Color intermedio entre dos colores '#rrggbb' (t=0 -> c1, t=1 -> c2). Simula transparencia."""
    return _hex(_mezcla(_rgb(c1), _rgb(c2), t))


def _distancia(x, y, ancho, alto, radio):
    """Distancia con signo de (x, y) al borde de un rectángulo redondeado: negativa = dentro."""
    qx = abs(x - ancho / 2) - (ancho / 2 - radio)
    qy = abs(y - alto / 2) - (alto / 2 - radio)
    return math.hypot(max(qx, 0.0), max(qy, 0.0)) + min(max(qx, qy), 0.0) - radio


def _cobertura(d):
    return 0.0 if d >= 0.5 else 1.0 if d <= -0.5 else 0.5 - d


def pintar_en(filas, x0, y0, ancho, alto, radio, arriba, abajo=None, borde=None,
              sombra=(0.0, 0.0, 1.0), brillo=0.0, anillo=None):
    """Pinta una forma redondeada sobre una matriz de colores RGB ya existente.

    arriba/abajo: colores del degradado vertical. sombra: (opacidad, desplazamiento
    hacia abajo, difuminado en px). brillo: opacidad del reflejo blanco superior.
    anillo: color del anillo de foco de teclado (accesibilidad), o None.
    """
    arr, abj = _rgb(arriba), _rgb(abajo or arriba)
    bor = _rgb(borde) if borde else None
    ani = _rgb(anillo) if anillo else None
    alfa_s, dy, difu = sombra
    blanco = (255, 255, 255)
    for py, fila in enumerate(filas):
        sy = py + 0.5 - y0
        t = min(max(sy / alto, 0.0), 1.0)
        relleno = _mezcla(arr, abj, t)
        for px in range(len(fila)):
            sx = px + 0.5 - x0
            col = fila[px]
            if alfa_s > 0:
                ds = _distancia(sx, sy - dy, ancho, alto, radio)
                if ds < difu:
                    col = _mezcla(col, SOMBRA_RGB, alfa_s * (1 - max(ds, 0.0) / difu) ** 2)
            d = _distancia(sx, sy, ancho, alto, radio)
            if ani is not None:
                a = min(max(1.5 - abs(d - 3.0), 0.0), 1.0)
                if a:
                    col = _mezcla(col, ani, a)
            cob = _cobertura(d)
            if cob > 0:
                c = relleno
                if brillo:
                    h = cob - _cobertura(_distancia(sx, sy - 1.2, ancho, alto, radio))
                    if h > 0:
                        c = _mezcla(c, blanco, brillo * h)
                if bor is not None:
                    b = cob - _cobertura(d + 1.0)
                    if b > 0:
                        c = _mezcla(c, bor, b)
                col = _mezcla(col, c, cob)
            fila[px] = col
    return filas


def lienzo(ancho, alto, fondo):
    f = _rgb(fondo)
    return [[f] * ancho for _ in range(alto)]


def a_imagen(maestro, filas):
    img = tk.PhotoImage(master=maestro, width=len(filas[0]), height=len(filas))
    img.put(" ".join("{" + " ".join(_hex(c) for c in fila) + "}" for fila in filas), to=(0, 0))
    return img


_CACHE_IMAGENES = {}


def imagen_cache(maestro, clave, fabricar):
    """Devuelve la imagen guardada para 'clave' o la fabrica una sola vez."""
    if clave not in _CACHE_IMAGENES:
        _CACHE_IMAGENES[clave] = a_imagen(maestro, fabricar())
    return _CACHE_IMAGENES[clave]


# Apariencia de los botones: (arriba, abajo, borde, texto, sombra, brillo) por estado.
_VERDE_TXT = "#FFFFFF"
APARIENCIA_BOTON = {
    "primario": {
        "normal": ("#078F3E", "#01722E", "#01652A", _VERDE_TXT, (0.30, 2.0, 5.0), 0.30),
        "hover": ("#0A9A44", "#017A31", "#01692B", _VERDE_TXT, (0.34, 3.0, 5.0), 0.34),
        "presionado": ("#015F26", "#016F2D", "#015524", _VERDE_TXT, (0.14, 0.5, 2.0), 0.0),
        "deshabilitado": ("#E6EBE8", "#E6EBE8", "#D9E0DC", "#97A69F", (0.04, 1.0, 2.0), 0.0),
    },
    "secundario": {
        "normal": ("#FFFFFF", "#F2F6F3", "#CBD5CF", "#0B5640", (0.12, 1.5, 4.0), 0.0),
        "hover": ("#FFFFFF", "#E9F4ED", "#9CC9AE", "#0B5640", (0.17, 2.5, 5.0), 0.0),
        "presionado": ("#DFEDE4", "#EAF3ED", "#9CC9AE", "#0B5640", (0.06, 0.5, 2.0), 0.0),
        "deshabilitado": ("#F5F7F6", "#F5F7F6", "#E1E7E3", "#A7B3AD", (0.0, 0.0, 1.0), 0.0),
    },
    "peligro": {
        "normal": ("#FFFFFF", "#F8F4F3", "#DCC6C3", "#B3261E", (0.12, 1.5, 4.0), 0.0),
        "hover": ("#FFFFFF", "#FBEAE8", "#E2A9A4", "#B3261E", (0.17, 2.5, 5.0), 0.0),
        "presionado": ("#F4D9D6", "#F9E7E5", "#E2A9A4", "#9C1F18", (0.06, 0.5, 2.0), 0.0),
        "deshabilitado": ("#F5F7F6", "#F5F7F6", "#E1E7E3", "#A7B3AD", (0.0, 0.0, 1.0), 0.0),
    },
}


class BotonPro(tk.Canvas):
    """Botón redondeado con degradado, sombra, efecto al pasar el mouse y al presionar.

    Se usa igual que un botón normal: configure(state="disabled"/"normal"),
    cget("state"), invoke(). Responde a Tab, Enter y barra espaciadora.
    """
    ALTO, RADIO, MARGEN = 36, 10, 8

    def __init__(self, padre, texto, comando=None, variante="secundario", fondo="#FFFFFF",
                 fuente=None, ancho=None, state="normal"):
        from tkinter import font as tkfont
        self._fuente = tkfont.Font(root=padre, font=fuente) if fuente else tkfont.nametofont("TkDefaultFont")
        self._ancho = ancho or max(92, self._fuente.measure(texto) + 40)
        m = self.MARGEN
        super().__init__(padre, width=self._ancho + 2 * m, height=self.ALTO + 2 * m, bg=fondo,
                         highlightthickness=0, bd=0, takefocus=1)
        self._fondo, self._variante, self._comando = fondo, variante, comando
        self._estado = state
        self._sobre = self._presionado = self._foco = False
        self._img = self.create_image(0, 0, anchor="nw")
        self._txt = self.create_text((self._ancho + 2 * m) / 2, (self.ALTO + 2 * m) / 2, text=texto,
                                     font=self._fuente)
        for evento, accion in (("<Enter>", self._entrar), ("<Leave>", self._salir),
                               ("<ButtonPress-1>", self._presionar), ("<ButtonRelease-1>", self._soltar),
                               ("<FocusIn>", lambda e: self._enfocar(True)),
                               ("<FocusOut>", lambda e: self._enfocar(False)),
                               ("<KeyPress-space>", lambda e: self.invoke()),
                               ("<KeyPress-Return>", lambda e: self.invoke())):
            self.bind(evento, accion, add="+")
        self._pintar()

    @property
    def activo(self):
        return self._estado != "disabled"

    def _modo(self):
        if not self.activo:
            return "deshabilitado"
        if self._presionado and self._sobre:
            return "presionado"
        return "hover" if self._sobre else "normal"

    def _pintar(self):
        modo = self._modo()
        arriba, abajo, borde, texto, sombra, brillo = APARIENCIA_BOTON[self._variante][modo]
        anillo = COLOR["verde"] if self._foco and self.activo else None
        m, w, h = self.MARGEN, self._ancho, self.ALTO
        clave = ("boton", w, self._variante, modo, bool(anillo), self._fondo)
        img = imagen_cache(self, clave, lambda: pintar_en(
            lienzo(w + 2 * m, h + 2 * m, self._fondo), m, m, w, h, self.RADIO,
            arriba, abajo, borde, sombra, brillo, anillo))
        self.itemconfigure(self._img, image=img)
        self.itemconfigure(self._txt, fill=texto)
        desplazamiento = 1 if modo == "presionado" else 0
        self.coords(self._txt, (w + 2 * m) / 2, (h + 2 * m) / 2 + desplazamiento)
        super().configure(cursor="hand2" if self.activo else "arrow", takefocus=1 if self.activo else 0)

    def _entrar(self, _e):
        self._sobre = True
        self._pintar()

    def _salir(self, _e):
        self._sobre = False
        self._pintar()

    def _presionar(self, _e):
        if self.activo:
            self._presionado = True
            self._pintar()

    def _soltar(self, _e):
        ejecutar = self._presionado and self._sobre and self.activo
        self._presionado = False
        self._pintar()
        if ejecutar:
            self.invoke()

    def _enfocar(self, valor):
        self._foco = valor
        self._pintar()

    def invoke(self):
        if self.activo and self._comando:
            self._comando()

    def configure(self, cnf=None, **kw):
        if cnf:
            kw.update(cnf)
        repintar = False
        if "state" in kw:
            self._estado = str(kw.pop("state"))
            self._presionado = self._presionado and self.activo
            repintar = True
        if "text" in kw:
            self.itemconfigure(self._txt, text=kw.pop("text"))
        if "command" in kw:
            self._comando = kw.pop("command")
        resultado = super().configure(**kw) if kw else None
        if repintar:
            self._pintar()
        return resultado

    config = configure

    def cget(self, clave):
        if clave == "state":
            return self._estado
        if clave == "text":
            return self.itemcget(self._txt, "text")
        return super().cget(clave)

    __getitem__ = cget


class Panel(tk.Canvas):
    """Tarjeta blanca con esquinas redondeadas, borde fino y sombra suave.

    Los widgets se ponen dentro de panel.interior. Para que cambiar el tamaño de
    la ventana sea fluido, la tarjeta se arma en 9 piezas: 4 esquinas pintadas y
    bordes/centro como líneas de color (técnica "9-slice").
    """
    RADIO, MARGEN = 14, 10
    SOMBRA = (0.07, 2.0, 8.0)

    def __init__(self, padre, fondo, relleno=(16, 10), ajustar_alto=True):
        super().__init__(padre, bg=fondo, highlightthickness=0, bd=0)
        self._fondo, self._ajustar = fondo, ajustar_alto
        self._px, self._py = relleno
        r, m = self.RADIO, self.MARGEN
        self._k = k = r + m
        self._base = pintar_en(lienzo(2 * k + 1, 2 * k + 1, fondo), m, m, 2 * r + 1, 2 * r + 1, r,
                               COLOR["blanco"], borde="#E1E7E3", sombra=self.SOMBRA)
        b = self._base
        self._esquinas = [a_imagen(self, [fila[x0:x0 + k] for fila in b[y0:y0 + k]])
                          for x0, y0 in ((0, 0), (k + 1, 0), (0, k + 1), (k + 1, k + 1))]
        self.interior = tk.Frame(self, bg=COLOR["blanco"])
        self._ventana = self.create_window(k + self._px - r, k + self._py - r, window=self.interior, anchor="nw")
        self.bind("<Configure>", self._redibujar)
        if ajustar_alto:
            self.interior.bind("<Configure>", self._ajustar_altura, add="+")

    def _desde_borde(self):
        return self._k - self.RADIO  # = MARGEN: espacio de la sombra alrededor

    def _ajustar_altura(self, evento):
        alto = evento.height + 2 * (self._desde_borde() + self._py)
        if int(self.cget("height")) != alto:
            super().configure(height=alto)

    def _redibujar(self, evento):
        w, h, k, b = evento.width, evento.height, self._k, self._base
        if w < 2 * k + 2 or h < 2 * k + 2:
            return
        self.delete("fondo")
        for img, (x, y) in zip(self._esquinas, ((0, 0), (w - k, 0), (0, h - k), (w - k, h - k))):
            self.create_image(x, y, image=img, anchor="nw", tags="fondo")
        for i in range(k):
            self.create_rectangle(k, i, w - k, i + 1, fill=_hex(b[i][k]), width=0, tags="fondo")
            self.create_rectangle(k, h - k + i, w - k, h - k + i + 1, fill=_hex(b[k + 1 + i][k]), width=0,
                                  tags="fondo")
            self.create_rectangle(i, k, i + 1, h - k, fill=_hex(b[k][i]), width=0, tags="fondo")
            self.create_rectangle(w - k + i, k, w - k + i + 1, h - k, fill=_hex(b[k][k + 1 + i]), width=0,
                                  tags="fondo")
        self.create_rectangle(k, k, w - k, h - k, fill=_hex(b[k][k]), width=0, tags="fondo")
        self.tag_lower("fondo")
        e = self._desde_borde()
        self.coords(self._ventana, e + self._px, e + self._py)
        opciones = {"width": max(w - 2 * (e + self._px), 1)}
        if not self._ajustar:
            opciones["height"] = max(h - 2 * (e + self._py), 1)
        self.itemconfigure(self._ventana, **opciones)


class Segmentado(tk.Canvas):
    """Control segmentado estilo Apple (p. ej. Resultados | Registro del proceso)."""
    ALTO, RADIO, MARGEN, HOLGURA = 30, 9, 5, 3

    def __init__(self, padre, opciones, al_cambiar, fondo, fuente, fuente_sel):
        from tkinter import font as tkfont
        self._f, self._fs = tkfont.Font(root=padre, font=fuente), tkfont.Font(root=padre, font=fuente_sel)
        self._seg = max(self._fs.measure(o) for o in opciones) + 32
        self._ancho = self._seg * len(opciones) + 2 * self.HOLGURA
        m = self.MARGEN
        super().__init__(padre, width=self._ancho + 2 * m, height=self.ALTO + 2 * m, bg=fondo,
                         highlightthickness=0, bd=0, takefocus=1, cursor="hand2")
        self._opciones, self._al_cambiar, self._fondo = opciones, al_cambiar, fondo
        self.seleccion, self._foco = 0, False
        self._img = self.create_image(0, 0, anchor="nw")
        self._textos = [self.create_text(m + self.HOLGURA + self._seg * (i + 0.5), m + self.ALTO / 2, text=o)
                        for i, o in enumerate(opciones)]
        self.bind("<ButtonPress-1>", self._clic)
        self.bind("<KeyPress-Left>", lambda e: self.seleccionar(self.seleccion - 1))
        self.bind("<KeyPress-Right>", lambda e: self.seleccionar(self.seleccion + 1))
        self.bind("<FocusIn>", lambda e: self._enfocar(True))
        self.bind("<FocusOut>", lambda e: self._enfocar(False))
        self._pintar()

    def _pintar(self):
        m, hg, sel = self.MARGEN, self.HOLGURA, self.seleccion
        pista = mezclar(self._fondo, COLOR["verde_oscuro"], 0.07)  # gris verdoso translúcido

        def fabricar():
            filas = lienzo(self._ancho + 2 * m, self.ALTO + 2 * m, self._fondo)
            pintar_en(filas, m, m, self._ancho, self.ALTO, self.RADIO, pista,
                      anillo=COLOR["verde"] if self._foco else None)
            return pintar_en(filas, m + hg + self._seg * sel, m + hg, self._seg, self.ALTO - 2 * hg,
                             self.RADIO - 2, "#FFFFFF", "#FBFCFB", "#DCE3DF", (0.14, 1.0, 3.0))
        self.itemconfigure(self._img, image=imagen_cache(
            self, ("seg", self._ancho, sel, self._foco, self._fondo), fabricar))
        for i, t in enumerate(self._textos):
            self.itemconfigure(t, font=self._fs if i == sel else self._f,
                               fill=COLOR["verde_oscuro"] if i == sel else COLOR["texto_suave"])

    def _clic(self, evento):
        i = int((evento.x - self.MARGEN - self.HOLGURA) // self._seg)
        if 0 <= i < len(self._opciones):
            self.seleccionar(i)

    def _enfocar(self, valor):
        self._foco = valor
        self._pintar()

    def seleccionar(self, i):
        i = max(0, min(len(self._opciones) - 1, i))
        if i != self.seleccion:
            self.seleccion = i
            self._pintar()
            self._al_cambiar(i)


class Chip(tk.Canvas):
    """Contador en forma de píldora de color: número en negrita y nombre del estado."""
    ALTO = 26

    def __init__(self, padre, titulo, color, fondo_chip, fondo, fuente, fuente_num):
        from tkinter import font as tkfont
        self._fn = tkfont.Font(root=padre, font=fuente_num)
        f = tkfont.Font(root=padre, font=fuente)
        self._ancho = 9 + self._fn.measure("0000") + 5 + f.measure(titulo) + 10
        super().__init__(padre, width=self._ancho, height=self.ALTO, bg=fondo, highlightthickness=0, bd=0)
        img = imagen_cache(self, ("chip", self._ancho, fondo_chip, fondo), lambda: pintar_en(
            lienzo(self._ancho, self.ALTO, fondo), 0, 0, self._ancho, self.ALTO, self.ALTO / 2,
            fondo_chip, borde=mezclar(fondo_chip, color, 0.16)))
        self.create_image(0, 0, image=img, anchor="nw")
        self._num = self.create_text(9, self.ALTO / 2, text="0", anchor="w", font=self._fn, fill=color)
        self._tit = self.create_text(0, self.ALTO / 2, text=titulo, anchor="w", font=f, fill=color)
        self.valor = 0
        self.fijar(0)

    def fijar(self, n):
        self.valor = n
        self.itemconfigure(self._num, text=str(n))
        self.coords(self._tit, 9 + self._fn.measure(str(n)) + 5, self.ALTO / 2)


class BarraProgreso(tk.Canvas):
    """Barra de progreso delgada con extremos redondeados."""
    GROSOR = 6

    def __init__(self, padre, fondo):
        super().__init__(padre, height=self.GROSOR + 4, bg=fondo, highlightthickness=0, bd=0)
        self.valor, self.maximo = 0, 1
        self.bind("<Configure>", lambda e: self._pintar())

    def fijar(self, valor=None, maximo=None):
        if maximo is not None:
            self.maximo = max(maximo, 1)
        if valor is not None:
            self.valor = valor
        self._pintar()

    def _pintar(self):
        self.delete("all")
        w, y, g = self.winfo_width(), (self.GROSOR + 4) / 2, self.GROSOR
        if w < 2 * g:
            return
        self.create_line(g / 2, y, w - g / 2, y, width=g, capstyle="round", fill="#E3E9E5")
        fraccion = min(max(self.valor / self.maximo, 0), 1)
        if fraccion > 0:
            self.create_line(g / 2, y, g / 2 + (w - g) * fraccion, y, width=g, capstyle="round",
                             fill=COLOR["verde"])


class Insignia(tk.Canvas):
    """Círculo verde con el número del paso (1, 2, 3)."""
    TAM = 24

    def __init__(self, padre, numero, fondo, fuente):
        t = self.TAM
        super().__init__(padre, width=t, height=t, bg=fondo, highlightthickness=0, bd=0)
        img = imagen_cache(self, ("insignia", fondo), lambda: pintar_en(
            lienzo(t, t, fondo), 0, 0, t, t, t / 2, "#0A9341", "#01722E", brillo=0.25))
        self.create_image(0, 0, image=img, anchor="nw")
        self.create_text(t / 2, t / 2, text=str(numero), fill="#FFFFFF", font=fuente)


class Ayuda:
    """Globo de ayuda que aparece al dejar el mouse sobre un control."""

    def __init__(self, widget, texto, fuente):
        self.widget, self.texto, self.fuente = widget, texto, fuente
        self._ventana = self._tarea = None
        widget.bind("<Enter>", self._programar, add="+")
        widget.bind("<Leave>", self._ocultar, add="+")
        widget.bind("<ButtonPress>", self._ocultar, add="+")

    def _programar(self, _e):
        self._tarea = self.widget.after(650, self._mostrar)

    def _mostrar(self):
        if self._ventana:
            return
        x = self.widget.winfo_rootx() + 8
        y = self.widget.winfo_rooty() + self.widget.winfo_height() - 4
        self._ventana = v = tk.Toplevel(self.widget)
        v.wm_overrideredirect(True)
        v.wm_geometry(f"+{x}+{y}")
        marco = tk.Frame(v, bg=COLOR["linea"], padx=1, pady=1)
        marco.pack()
        tk.Label(marco, text=self.texto, bg="#FFFFFF", fg=COLOR["texto"], font=self.fuente, justify="left",
                 wraplength=320, padx=10, pady=6).pack()

    def _ocultar(self, _e=None):
        if self._tarea:
            self.widget.after_cancel(self._tarea)
            self._tarea = None
        if self._ventana:
            self._ventana.destroy()
            self._ventana = None


# Estado de la sesión -> (color del punto, título, explicación)
AVISO_INACTIVIDAD_MIN = 10  # VUR cierra la sesión por inactividad; se avisa antes
# Durante un proceso masivo la página de inicio se recarga cada RENOVAR_SESION_MIN minutos,
# entre una matrícula y otra, para renovar la sesión (no gasta cupo). Solo mientras el
# funcionario tiene un proceso en curso; con el programa quieto no se renueva nada.
RENOVAR_SESION_MIN = 8
ESTADOS_SESION = {
    "cerrada": ("#9AA8A1", "Sin sesión", "VUR no está abierto en el programa. Se abrirá al consultar."),
    "esperando": ("#E0A100", "Esperando ingreso", "Inicie sesión y resuelva el captcha en Chrome."),
    "activa": ("#018D38", "Sesión activa", "VUR está respondiendo."),
    "inactiva": ("#E0A100", "Sesión inactiva", "Sin actividad reciente: VUR puede pedir ingresar de nuevo."),
    "vencida": ("#B3261E", "Sesión vencida", "VUR cerró la sesión: ingrese de nuevo en Chrome."),
    "limite": ("#B3261E", "Cupo agotado", "VUR no acepta más consultas de este usuario hoy."),
    "pestana": ("#3561AB", "VUR abierto en su Chrome",
                "Se usará esa pestaña al consultar (se verifica la sesión sin gastar cupo)."),
}


class Semaforo(tk.Frame):
    """Indicador del estado de la sesión de VUR (punto de color + texto)."""

    def __init__(self, padre, fondo, fuente, fuente_detalle):
        super().__init__(padre, bg=fondo)
        self._fondo = fondo
        self._punto = tk.Canvas(self, width=20, height=20, bg=fondo, highlightthickness=0, bd=0)
        self._punto.pack(side="left", padx=(0, 8))
        self._img = self._punto.create_image(0, 0, anchor="nw")
        textos = tk.Frame(self, bg=fondo)
        textos.pack(side="left")
        self._titulo = tk.Label(textos, bg=fondo, fg=COLOR["texto"], font=fuente, anchor="w")
        self._titulo.pack(anchor="w")
        self._detalle = tk.Label(textos, bg=fondo, fg=COLOR["texto_suave"], font=fuente_detalle, anchor="w")
        self._detalle.pack(anchor="w")
        self.estado = None
        self.fijar("cerrada")

    def fijar(self, estado, detalle=None):
        color, titulo, explicacion = ESTADOS_SESION[estado]
        if estado != self.estado:
            img = imagen_cache(self, ("semaforo", color, self._fondo), lambda: pintar_en(
                lienzo(20, 20, self._fondo), 2, 2, 16, 16, 8, mezclar(color, "#FFFFFF", 0.25), color,
                sombra=(0.18, 0.5, 2.0), brillo=0.35))
            self._punto.itemconfigure(self._img, image=img)
            self.estado = estado
        self._titulo.configure(text=f"VUR · {titulo}")
        self._detalle.configure(text=detalle or explicacion)


def colorear_barra_titulo(ventana, fondo="#FFFFFF", texto="#1C2723"):
    """Windows 11: pinta la barra de título del color del encabezado (en Windows 10 no hace nada)."""
    import sys
    if sys.platform != "win32":
        return
    try:
        import ctypes
        ventana.update_idletasks()
        hwnd = ctypes.windll.user32.GetParent(ventana.winfo_id())

        def colorref(color):
            r, g, b = _rgb(color)
            return ctypes.c_int(r | (g << 8) | (b << 16))
        for atributo, valor in ((34, colorref(COLOR["linea"])), (35, colorref(fondo)), (36, colorref(texto))):
            ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, atributo, ctypes.byref(valor), ctypes.sizeof(valor))
    except Exception:  # noqa: BLE001 - estético; nunca debe impedir abrir el programa
        pass


class App:
    def __init__(self, root):
        self.root = root
        self.root.title(f"{TITULO_APLICATIVO} · {SECRETARIA} · {DEPENDENCIA} · Gobernación de Antioquia")
        self.root.geometry("1180x860")
        self.root.minsize(1120, 640)
        self.root.configure(bg=COLOR["fondo"])

        self.cola = queue.Queue()
        self.detener = threading.Event()
        self.lock = threading.Lock()
        self.df = None
        self.resultados = []
        self.ruta_excel = None
        self.hilo = None
        self.cliente = None
        self._logo = None

        self._fuentes()
        self._estilos()
        self.forzar_vur = tk.BooleanVar(value=False)
        self._inicio_proceso = self._fin_proceso = None   # indicador de tiempo
        self._hechas = 0
        self._ultima_respuesta = None   # hora de la última respuesta de VUR (para el aviso de inactividad)
        self._forzar = False
        self.n_historico = 0
        self._construir_ui()
        self._construir_menu()
        if CONECTOR.iniciar():
            self.root.after(3000, self._revisar_conector)
        else:
            self._log(f"Conector: el puerto {PUERTO_CONECTOR} está ocupado (¿hay otra ventana del programa abierta?).")
        colorear_barra_titulo(self.root)
        icono = CARPETA_RECURSOS / "icono_vur.ico"
        if icono.exists():
            try:
                self.root.iconbitmap(default=str(icono))
            except tk.TclError:
                pass
        self.usuario, self.equipo = _usuario_equipo()
        self.historico = Historico(log=self.log_hilo)
        try:
            n = self.historico.cargar()
            self._log(f"Histórico: {n} matrícula(s) consultadas antes, en {self.historico.carpeta}")
        except Exception as e:  # noqa: BLE001 - el histórico nunca debe impedir abrir el programa
            self._log(f"Histórico no disponible: {type(e).__name__}: {e}")
        self.root.protocol("WM_DELETE_WINDOW", self._al_cerrar)
        self.root.after(100, self._procesar_cola)
        self.root.after(1000, self._vigilar_sesion)
        self._version_ofrecida = None   # para no insistir con la misma versión en esta sesión
        self.root.after(6000, self._buscar_actualizacion)

    # --- Apariencia ------------------------------------------------------------

    def _fuentes(self):
        from tkinter import font as tkfont
        familias = set(tkfont.families(self.root))
        base = next((f for f in ("Poppins", "Segoe UI", "Helvetica") if f in familias), "TkDefaultFont")
        self.f_titulo = (base, 15, "bold")
        self.f_subtitulo = (base, 10)
        self.f_subtitulo_negrita = (base, 10, "bold")
        self.f_pequena_negrita = (base, 9, "bold")
        self.f_seccion = (base, 11, "bold")
        self.f_boton = (base, 10, "bold")
        self.f_texto = (base, 10)
        self.f_pequena = (base, 9)
        self.f_mini = (base, 8)
        self.f_numero = (base, 10, "bold")
        self.f_mono = ("Consolas", 9) if "Consolas" in familias else ("Courier New", 9)

    def _estilos(self):
        st = ttk.Style(self.root)
        st.theme_use("clam")
        c = COLOR
        st.configure(".", background=c["fondo"], foreground=c["texto"], font=self.f_texto)
        st.configure("Treeview", background=c["blanco"], fieldbackground=c["blanco"], rowheight=28,
                     font=self.f_texto, borderwidth=0, relief="flat")
        st.layout("Treeview", [("Treeview.treearea", {"sticky": "nswe"})])  # sin marco alrededor
        st.configure("Treeview.Heading", background="#F7F9F8", foreground=c["texto_suave"],
                     font=self.f_pequena_negrita, relief="flat", borderwidth=0, padding=(8, 7))
        st.map("Treeview.Heading", background=[("active", "#EDF3EF")])
        st.map("Treeview", background=[("selected", c["verde"])], foreground=[("selected", c["blanco"])])
        st.configure("Vertical.TScrollbar", gripcount=0, background="#D5DDD8", troughcolor=c["blanco"],
                     bordercolor=c["blanco"], lightcolor="#D5DDD8", darkcolor="#D5DDD8",
                     arrowcolor=c["texto_suave"], relief="flat", arrowsize=11)
        st.map("Vertical.TScrollbar", background=[("active", "#B9C6BE")])
        st.configure("Opcion.TCheckbutton", background=c["blanco"], foreground=c["texto"], font=self.f_pequena,
                     indicatorcolor=c["blanco"], indicatorbackground=c["blanco"])
        st.map("Opcion.TCheckbutton", indicatorcolor=[("selected", c["verde"]), ("pressed", "#E3F4EA")],
               background=[("active", c["blanco"])])

    def _cargar_logo(self, contenedor):
        """Muestra el logo oficial sin caja: el PNG tiene fondo transparente y va sobre blanco."""
        # Logo oficial sin margen, 157 x 70 px (mínimo del manual: 150 x 67), guardado al final del archivo.
        try:
            self._logo = tk.PhotoImage(data="".join(RECURSOS["logo_gobernacion_app.png"].split()))
            tk.Label(contenedor, image=self._logo, bg=COLOR["blanco"], bd=0).pack(side="left", padx=(24, 18), pady=10)
            return
        except (tk.TclError, KeyError):
            pass
        tk.Label(contenedor, text="GOBERNACIÓN\nDE ANTIOQUIA", bg=COLOR["blanco"], fg=COLOR["verde_oscuro"],
                 font=self.f_seccion, justify="left").pack(side="left", padx=(24, 18), pady=14)

    # --- Construcción de la interfaz -------------------------------------------

    def _boton(self, padre, texto, comando, variante="secundario", ayuda=None, **kw):
        b = BotonPro(padre, texto, comando, variante=variante, fondo=COLOR["blanco"], fuente=self.f_boton, **kw)
        if ayuda:
            Ayuda(b, ayuda, self.f_pequena)
        return b

    def _paso(self, padre, columna, numero):
        grupo = tk.Frame(padre, bg=COLOR["blanco"])
        grupo.grid(row=0, column=columna, sticky="w")
        Insignia(grupo, numero, COLOR["blanco"], self.f_pequena_negrita).pack(side="left", padx=(0, 4))
        return grupo

    def _divisor(self, padre, columna):
        tk.Frame(padre, bg=COLOR["linea"], width=1).grid(row=0, column=columna, sticky="ns", padx=10, pady=10)

    def _construir_ui(self):
        c = COLOR
        # Encabezado: blanco, como pide el manual para el logo (fondo blanco sin contenedor).
        cab = tk.Frame(self.root, bg=c["blanco"])
        cab.pack(fill="x")
        self._cargar_logo(cab)
        tk.Frame(cab, bg=c["linea"], width=1).pack(side="left", fill="y", pady=20, padx=(0, 18))
        textos = tk.Frame(cab, bg=c["blanco"])
        textos.pack(side="left")
        tk.Label(textos, text=TITULO_APLICATIVO, bg=c["blanco"], fg=c["verde_oscuro"],
                 font=self.f_titulo).pack(anchor="w")
        tk.Label(textos, text=f"{SECRETARIA}  ·  {DEPENDENCIA}", bg=c["blanco"],
                 fg=c["verde"], font=self.f_subtitulo_negrita).pack(anchor="w")
        self.semaforo = Semaforo(cab, c["blanco"], self.f_subtitulo_negrita, self.f_pequena)
        self.semaforo.pack(side="right", padx=(0, 28))
        Ayuda(self.semaforo, "Estado de la sesión en VUR.\nVerde: activa. Amarillo: esperando ingreso o sin "
                             f"actividad por más de {AVISO_INACTIVIDAD_MIN} min. Rojo: vencida o cupo diario "
                             "agotado. Gris: Chrome cerrado.\nAl terminar un proceso, Chrome queda abierto para "
                             "reutilizar la sesión en el siguiente sin volver a resolver el captcha.", self.f_pequena)
        tk.Frame(self.root, bg=c["verde"], height=2).pack(fill="x")  # filete institucional

        # Pie
        pie = tk.Frame(self.root, bg=c["fondo"])
        pie.pack(side="bottom", fill="x", padx=24, pady=(0, 8))
        tk.Label(pie, text=f"Proyectos: {FUENTE_DATOS}", bg=c["fondo"], fg=c["texto_suave"],
                 font=self.f_mini).pack(side="left")
        tk.Label(pie, text=CREDITO, bg=c["fondo"], fg=c["verde_oscuro"],
                 font=self.f_pequena_negrita).pack(side="right")
        self.lbl_version = tk.Label(pie, text=f"Versión {VERSION_APLICATIVO}   ·",
                                    bg=c["fondo"], fg=c["texto_suave"], font=self.f_mini, cursor="hand2")
        self.lbl_version.pack(side="right", padx=(0, 6))
        self.lbl_version.bind("<Button-1>", lambda e: self._buscar_actualizacion(manual=True))

        cuerpo = tk.Frame(self.root, bg=c["fondo"])
        cuerpo.pack(fill="both", expand=True, padx=12, pady=(6, 0))

        # 1) Barra de acciones: los tres pasos en una sola fila compacta.
        barra = Panel(cuerpo, c["fondo"], relleno=(14, 6))
        barra.pack(fill="x")
        fila = barra.interior
        fila.columnconfigure(0, weight=1)

        g1 = self._paso(fila, 0, 1)
        self.btn_seleccionar = self._boton(
            g1, "Seleccionar Excel", self.seleccionar_excel,
            ayuda="Elija el Excel con la columna de matrículas (por ejemplo 001-123456).")
        self.btn_seleccionar.pack(side="left")
        self._divisor(fila, 1)

        g2 = self._paso(fila, 2, 2)
        self.btn_iniciar = self._boton(
            g2, "Iniciar consultas", self.iniciar, "primario",
            ayuda="Abre Chrome en VUR. Usted inicia sesión y resuelve el captcha; luego el programa consulta "
                  "todas las matrículas y sus matrices.")
        self.btn_iniciar.pack(side="left")
        self.btn_detener = self._boton(g2, "Detener", self.solicitar_detener, "peligro", state="disabled",
                                       ayuda="Se detiene al terminar la matrícula actual y guarda el parcial.")
        self.btn_detener.pack(side="left")
        self._divisor(fila, 3)

        g3 = self._paso(fila, 4, 3)
        self.btn_guardar = self._boton(g3, "Guardar Excel", self.guardar,
                                       ayuda="Guarda todos los resultados con el formato institucional. Además, durante la "
                                             f"consulta se guarda un parcial automático cada {GUARDADO_PARCIAL_CADA} "
                                             "matrículas.")
        self.btn_guardar.pack(side="left")
        self.btn_comparar = self._boton(
            g3, "Comparar", self.comparar,
            ayuda="Compara dos Excel de resultados del mismo lote (por ejemplo el de hoy con uno anterior) y "
                  "genera un Excel con lo que cambió y la causa probable.")
        self.btn_comparar.pack(side="left")

        # 2) Estado de la consulta: progreso, avisos y contadores en poco espacio.
        estado = Panel(cuerpo, c["fondo"], relleno=(18, 8))
        estado.pack(fill="x", pady=(0, 0))
        e = estado.interior
        sup = tk.Frame(e, bg=c["blanco"])
        sup.pack(fill="x")
        self.lbl_archivo = tk.Label(sup, text="Sin archivo cargado", bg=c["blanco"], fg=c["texto_suave"],
                                    font=self.f_pequena)
        self.lbl_archivo.pack(side="left", padx=(0, 14))
        self.lbl_progreso = tk.Label(sup, text="Sin consulta en curso", bg=c["blanco"], fg=c["texto"],
                                     font=self.f_subtitulo_negrita)
        self.lbl_progreso.pack(side="left")
        self.lbl_revisar = tk.Label(sup, text="", bg=c["blanco"], fg="#A3570A", font=self.f_pequena_negrita)
        self.lbl_revisar.pack(side="left", padx=(16, 0))
        self.n_revisar = 0
        self.lbl_consultas = tk.Label(sup, text="", bg=c["blanco"], fg=c["texto_suave"], font=self.f_pequena)
        self.lbl_consultas.pack(side="right")
        fila_barra = tk.Frame(e, bg=c["blanco"])
        fila_barra.pack(fill="x", pady=(6, 8))
        self.lbl_tiempo = tk.Label(fila_barra, text="", bg=c["blanco"], fg=c["verde_oscuro"],
                                   font=self.f_pequena_negrita)
        self.lbl_tiempo.pack(side="right", padx=(14, 0))
        Ayuda(self.lbl_tiempo, "Tiempo del proceso: transcurrido, promedio por matrícula y estimación de lo que "
                               "falta (se ajusta a medida que avanza; las matrículas tomadas del histórico son "
                               "instantáneas y las que tienen muchas matrices tardan más).", self.f_pequena)
        self.progreso = BarraProgreso(fila_barra, c["blanco"])
        self.progreso.pack(side="left", fill="x", expand=True)
        chips = tk.Frame(e, bg=c["blanco"])
        chips.pack(fill="x")
        self.contadores = {}
        for estado_reg, (titulo, color, fondo) in ESTILO_ESTADO.items():
            chip = Chip(chips, titulo, color, fondo, c["blanco"], self.f_pequena, self.f_numero)
            chip.pack(side="left", padx=(0, 6))
            self.contadores[estado_reg] = chip
        self.chk_forzar = ttk.Checkbutton(chips, text="Forzar consulta en VUR", variable=self.forzar_vur,
                                          style="Opcion.TCheckbutton", takefocus=1)
        self.chk_forzar.pack(side="right")
        Ayuda(self.chk_forzar, "Marcado: consulta todas las matrículas en VUR aunque estén en el histórico. "
                               f"Sin marcar: las consultadas hace menos de {VIGENCIA_HISTORICO_DIAS} días con "
                               "resultado ALTA se toman del histórico, sin gastar cupo de VUR.", self.f_pequena)

        # 3) Resultados: ocupan todo el espacio restante.
        resultados = Panel(cuerpo, c["fondo"], relleno=(2, 2), ajustar_alto=False)
        resultados.pack(fill="both", expand=True)
        r = resultados.interior
        r.rowconfigure(2, weight=1)
        r.columnconfigure(0, weight=1)
        cab_r = tk.Frame(r, bg=c["blanco"])
        cab_r.grid(row=0, column=0, sticky="ew", padx=(8, 14), pady=(2, 2))
        self.segmentos = Segmentado(cab_r, ["Resultados", "Registro del proceso"], self._mostrar_vista,
                                    c["blanco"], self.f_texto, self.f_subtitulo_negrita)
        self.segmentos.pack(side="left")
        # Consulta de UNA matrícula escrita a mano (sin cargar Excel).
        g4 = tk.Frame(cab_r, bg=c["blanco"])
        g4.pack(side="right")
        tk.Label(g4, text="Consultar una matrícula", bg=c["blanco"], fg=c["verde_oscuro"],
                 font=self.f_pequena_negrita).pack(side="left", padx=(0, 8))
        marco_entrada = tk.Frame(g4, bg=c["linea"], padx=1, pady=1)
        marco_entrada.pack(side="left", padx=(0, 6))
        self.txt_una = tk.Entry(marco_entrada, width=13, font=self.f_texto, relief="flat", bd=4,
                                bg=c["blanco"], fg=c["texto"], insertbackground=c["texto"])
        self.txt_una.pack()
        self._marcador_una = "035-457"
        self._poner_marcador_una()
        self.txt_una.bind("<FocusIn>", self._quitar_marcador_una)
        self.txt_una.bind("<FocusOut>", lambda e: self._poner_marcador_una())
        self.txt_una.bind("<Return>", lambda e: self.consultar_una())
        Ayuda(self.txt_una, "Escriba una matrícula (círculo-número, por ejemplo 035-457) y pulse Enter o "
                            "«Consultar una». No hace falta cargar un Excel.", self.f_pequena)
        self.btn_una = self._boton(
            g4, "Consultar", self.consultar_una,
            ayuda="Consulta en VUR solo la matrícula escrita (siempre en VUR, no en el histórico) y muestra el "
                  "resultado en una ventana, desde donde se puede guardar en Excel.")
        self.btn_una.pack(side="left")
        tk.Label(cab_r, text="Doble clic en una fila: detalle", bg=c["blanco"], fg=c["texto_suave"],
                 font=self.f_pequena).pack(side="right", padx=(0, 18))
        tk.Frame(r, bg=c["linea"], height=1).grid(row=1, column=0, sticky="ew")

        self.vista_tabla = tk.Frame(r, bg=c["blanco"])
        self.vista_tabla.grid(row=2, column=0, sticky="nsew", padx=(1, 1), pady=(0, 10))
        self.tabla = ttk.Treeview(self.vista_tabla, columns=[col[0] for col in COLUMNAS_TABLA], show="headings",
                                  selectmode="browse")
        for col, titulo, ancho in COLUMNAS_TABLA:
            self.tabla.heading(col, text=titulo.upper(), anchor="w")
            self.tabla.column(col, width=ancho, anchor="w", stretch=col in ("Propietario_Gravado", "Estado"))
        for estado_reg, (_, color, fondo) in ESTILO_ESTADO.items():
            self.tabla.tag_configure(estado_reg, background=fondo, foreground=COLOR["texto"])
        barra_v = ttk.Scrollbar(self.vista_tabla, orient="vertical", command=self.tabla.yview)
        self.tabla.configure(yscrollcommand=barra_v.set)
        barra_v.pack(side="right", fill="y")  # primero la barra: así nunca queda fuera de la ventana
        self.tabla.pack(side="left", fill="both", expand=True)
        self.tabla.bind("<Double-1>", self._ver_detalle)
        self.tabla.bind("<Return>", self._ver_detalle)
        # En Tk 8.6 el color de estado de la fila tapa el resaltado de selección; por eso
        # la fila elegida recibe temporalmente la etiqueta "seleccion" (verde, texto blanco).
        self.tabla.tag_configure("seleccion", background=c["verde"], foreground=c["blanco"])
        self._fila_marcada = None  # (iid, etiquetas originales)
        self.tabla.bind("<<TreeviewSelect>>", self._marcar_seleccion)
        self.lbl_vacio = tk.Label(self.vista_tabla, bg=c["blanco"], fg=c["texto_suave"], font=self.f_texto,
                                  justify="center", text="Aún no hay resultados.\n"
                                  "Seleccione el Excel de matrículas (paso 1) y pulse «Iniciar consultas» (paso 2).\n"
                                  "Para una sola matrícula, escríbala arriba a la derecha en «Consultar una matrícula».")
        self.lbl_vacio.place(relx=0.5, rely=0.45, anchor="center")

        self.vista_log = tk.Frame(r, bg=c["blanco"])
        self.vista_log.grid(row=2, column=0, sticky="nsew", padx=(1, 1), pady=(0, 10))
        self.txt_log = tk.Text(self.vista_log, height=12, state="disabled", font=self.f_mono, relief="flat",
                               bd=0, bg=COLOR["blanco"], fg=COLOR["texto"], padx=14, pady=10, wrap="word",
                               highlightthickness=0)
        barra_log = ttk.Scrollbar(self.vista_log, orient="vertical", command=self.txt_log.yview)
        self.txt_log.configure(yscrollcommand=barra_log.set)
        self.txt_log.pack(side="left", fill="both", expand=True)
        barra_log.pack(side="right", fill="y")
        self.vista_tabla.tkraise()

    def _marcar_seleccion(self, _evento=None):
        if self._fila_marcada and self.tabla.exists(self._fila_marcada[0]):
            self.tabla.item(self._fila_marcada[0], tags=self._fila_marcada[1])
        self._fila_marcada = None
        sel = self.tabla.selection()
        if sel:
            self._fila_marcada = (sel[0], self.tabla.item(sel[0], "tags"))
            self.tabla.item(sel[0], tags=("seleccion",))

    def _construir_menu(self):
        barra = tk.Menu(self.root)
        ayuda = tk.Menu(barra, tearoff=0)
        ayuda.add_command(label="Buscar actualización", command=lambda: self._buscar_actualizacion(manual=True))
        ayuda.add_command(label="Instalar conector de Chrome (VUR en una pestaña)", command=self._instalar_conector)
        ayuda.add_command(label="Abrir registro del proceso (archivo)", command=self._abrir_registro)
        ayuda.add_command(label="Diagnosticar una matrícula (soporte técnico)", command=self.diagnosticar)
        ayuda.add_separator()
        ayuda.add_command(label="Acerca de", accelerator="F1", command=self._acerca_de)
        barra.add_cascade(label="Ayuda", menu=ayuda)
        self.root.configure(menu=barra)
        self.root.bind("<F1>", lambda e: self._acerca_de())

    def _revisar_conector(self):
        """Cada 3 s: registra la primera vez que la extensión se reporta y avisa si está desactualizada."""
        try:
            ocupado = bool(self.hilo and self.hilo.is_alive())
            en_uso = self.cliente is not None and self.cliente.driver is not None
            if not ocupado and not en_uso:
                if CONECTOR.conectado():
                    if self.semaforo.estado in ("cerrada", "pestana"):
                        total, visibles = CONECTOR.pestanas()
                        detalle = None
                        if total > 1:
                            detalle = (f"{total} pestañas de VUR abiertas ({visibles} visibles). Con una sola, "
                                       "la conexión es más estable.")
                        self.semaforo.fijar("pestana", detalle)
                elif self.semaforo.estado == "pestana":
                    self.semaforo.fijar("cerrada")
            if CONECTOR.conectado():
                if not conector_conocido():
                    marcar_conector_visto(CONECTOR.version_extension)
                    self._log("Conector VUR detectado: desde ahora VUR se usa en una pestaña de su Chrome.")
                if (CONECTOR.version_extension and version_tupla(CONECTOR.version_extension)
                        < version_tupla(VERSION_CONECTOR) and not getattr(self, "_aviso_conector", False)):
                    self._aviso_conector = True
                    preparar_conector()
                    messagebox.showinfo("Conector VUR", "Hay una versión nueva del conector "
                                        f"({CONECTOR.version_extension} → {VERSION_CONECTOR}). Ya quedó copiada en su "
                                        "carpeta.\n\n1. En chrome://extensions pulse el botón de recargar (flecha "
                                        "circular) de «Conector VUR».\n2. Recargue con F5 las pestañas de VUR abiertas.",
                                        parent=self.root)
        finally:
            self.root.after(3000, self._revisar_conector)

    def _instalar_conector(self):
        import subprocess
        try:
            carpeta = preparar_conector()
        except OSError as e:
            messagebox.showerror("Conector VUR", f"No se pudo preparar la extensión: {e}", parent=self.root)
            return
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(str(carpeta))
        except tk.TclError:
            pass
        messagebox.showinfo(
            "Instalar conector de Chrome",
            "Con el conector, VUR se abre en una PESTAÑA de su Chrome normal, sin ventanas aparte.\n\n"
            "1. Se abrirá Chrome en chrome://extensions.\n"
            "2. Active «Modo de desarrollador» (arriba a la derecha).\n"
            "3. Pulse «Cargar extensión sin empaquetar» y elija esta carpeta (ya quedó copiada; puede "
            f"pegarla con Ctrl+V en la barra de la ventana):\n{carpeta}\n"
            "4. Abra VUR en una pestaña de su Chrome (si ya estaba abierto, recargue la pestaña con F5). "
            "El programa lo detectará solo: el indicador de arriba dirá «VUR abierto en su Chrome».\n\n"
            "La extensión solo se comunica con este equipo (127.0.0.1) y solo trabaja en páginas de VUR.",
            parent=self.root)
        exe = ruta_chrome()
        if exe:
            subprocess.Popen([exe, "chrome://extensions"])
        try:
            os.startfile(carpeta)  # solo Windows: abre la carpeta para verla
        except (AttributeError, OSError):
            pass

    def _abrir_registro(self):
        if not ARCHIVO_REGISTRO.exists():
            messagebox.showinfo("Registro", "Todavía no hay registro guardado.", parent=self.root)
            return
        try:
            os.startfile(ARCHIVO_REGISTRO)  # solo Windows
        except (AttributeError, OSError):
            messagebox.showinfo("Registro", f"El registro está en:\n{ARCHIVO_REGISTRO}", parent=self.root)

    def _acerca_de(self):
        import platform
        import selenium
        c = COLOR
        ven = tk.Toplevel(self.root)
        ven.title("Acerca de")
        ven.configure(bg=c["blanco"])
        ven.resizable(False, False)
        ven.transient(self.root)
        if self._logo:
            tk.Label(ven, image=self._logo, bg=c["blanco"]).pack(pady=(22, 8))
        tk.Label(ven, text=TITULO_APLICATIVO, bg=c["blanco"], fg=c["verde_oscuro"], font=self.f_titulo).pack()
        tk.Label(ven, text=f"{SECRETARIA}\n{DEPENDENCIA}", bg=c["blanco"], fg=c["verde"],
                 font=self.f_subtitulo_negrita, justify="center").pack(pady=(4, 12))
        tk.Frame(ven, bg=c["linea"], height=1).pack(fill="x", padx=28)
        datos = tk.Frame(ven, bg=c["blanco"])
        datos.pack(padx=28, pady=12)
        filas = [
            ("Versión", f"{VERSION_APLICATIVO} (BETA)"),
            ("Reglas de análisis", VERSION_REGLAS),
            ("Desarrollado por", "Alexander Gómez Avendaño"),
            ("Carpeta de trabajo", str(CARPETA_CONSULTAS.parent if CARPETA_CONSULTAS.name == "consultas"
                                       else CARPETA_CONSULTAS)),
            ("Histórico", str(self.historico.carpeta) if getattr(self, "historico", None) else "—"),
            ("Chrome", {"conector": "pestaña en su Chrome (conector)", "normal": "ventana aparte",
                        "prueba": "ventana aparte (modo de prueba)"}.get(getattr(self.cliente, "modo", ""), "cerrado")
                       + (f" · conector {CONECTOR.version_extension} activo, {CONECTOR.pestanas()[0]} pestaña(s)"
                          if CONECTOR.conectado() else
                          " · conector instalado" if conector_conocido() else " · conector no instalado")),
            ("Entorno", f"Python {platform.python_version()} · Selenium {selenium.__version__} · "
                        f"{platform.system()} {platform.release()}"),
        ]
        for i, (nombre, valor) in enumerate(filas):
            tk.Label(datos, text=nombre, bg=c["blanco"], fg=c["texto_suave"], font=self.f_pequena,
                     anchor="e").grid(row=i, column=0, sticky="e", padx=(0, 10), pady=1)
            tk.Label(datos, text=valor, bg=c["blanco"], fg=c["texto"], font=self.f_pequena, anchor="w",
                     wraplength=420, justify="left").grid(row=i, column=1, sticky="w", pady=1)
        tk.Label(ven, text="Gobernación de Antioquia · uso interno", bg=c["blanco"], fg=c["texto_suave"],
                 font=self.f_mini).pack(pady=(0, 6))
        botones = tk.Frame(ven, bg=c["blanco"])
        botones.pack(pady=(0, 18))
        BotonPro(botones, "Buscar actualización", lambda: self._buscar_actualizacion(manual=True),
                 variante="secundario", fuente=self.f_boton).pack(side="left")
        BotonPro(botones, "Cerrar", ven.destroy, variante="primario", fuente=self.f_boton).pack(side="left")
        ven.bind("<Escape>", lambda e: ven.destroy())
        colorear_barra_titulo(ven)

    def _buscar_actualizacion(self, manual=False):
        """Consulta en segundo plano la versión publicada; el resultado llega por la cola."""
        if not manual:
            self.root.after(REVISAR_ACTUALIZACION_HORAS * 3600 * 1000, self._buscar_actualizacion)
        threading.Thread(target=lambda: self.cola.put(("version", (version_publicada(), manual))),
                         daemon=True).start()

    def _ofrecer_actualizacion(self, publicada, manual):
        if not publicada:
            if manual:
                messagebox.showinfo("Actualización", "No se pudo consultar la versión publicada (sin internet o "
                                    "GitHub bloqueado).", parent=self.root)
            return
        if version_tupla(publicada) <= version_tupla(VERSION_APLICATIVO):
            if manual:
                messagebox.showinfo("Actualización", f"Ya tiene la última versión ({VERSION_APLICATIVO}).",
                                    parent=self.root)
            return
        if self.hilo and self.hilo.is_alive():
            self.root.after(60000, lambda: self._ofrecer_actualizacion(publicada, manual))  # al terminar el proceso
            return
        if publicada == self._version_ofrecida and not manual:
            return
        self._version_ofrecida = publicada
        self.lbl_version.configure(text=f"Versión {VERSION_APLICATIVO} · HAY ACTUALIZACIÓN {publicada}   ·",
                                   fg=COLOR["naranja"])
        if not messagebox.askyesno("Actualización disponible",
                                   f"Hay una versión nueva del programa: {publicada}\n(usted tiene {VERSION_APLICATIVO}).\n\n"
                                   "¿Actualizar ahora? Se descarga, se verifica con las pruebas automáticas y el "
                                   "programa se reinicia. Sus consultas e histórico no se tocan.", parent=self.root):
            return
        self.root.configure(cursor="watch")
        self.root.update()
        ok, motivo = instalar_actualizacion(self._log)
        self.root.configure(cursor="")
        self._log(f"Actualización a {publicada}: {motivo}")
        if not ok:
            messagebox.showwarning("Actualización", f"No se actualizó: {motivo}.\nSigue usando la versión "
                                   f"{VERSION_APLICATIVO}.", parent=self.root)
            return
        messagebox.showinfo("Actualización", f"Versión {publicada} {motivo}.\n\nEl programa se reiniciará.",
                            parent=self.root)
        import subprocess
        import sys
        python = python_sin_consola(sys.executable) or sys.executable   # el reinicio, sin ventana negra
        subprocess.Popen([str(python), str(Path(__file__).resolve())], cwd=str(CARPETA_RAIZ))
        self._al_cerrar()

    def _notificar_sesion(self, estado):
        """Llamado desde el hilo de consultas: el cambio se pinta en el hilo de la ventana."""
        self.cola.put(("sesion", estado))

    def _estado_sesion(self, estado):
        if estado == "activa":
            self._ultima_respuesta = datetime.now()
            self.semaforo.fijar("activa", f"Última respuesta de VUR: {self._ultima_respuesta:%H:%M}")
        else:
            if estado in ("cerrada", "vencida", "limite"):
                self._ultima_respuesta = None
            self.semaforo.fijar(estado)

    def _texto_tiempo(self):
        if not self._inicio_proceso:
            return ""
        total = len(self.df) if self.df is not None else 0
        return resumen_tiempo(self._inicio_proceso, self._hechas, total, self._fin_proceso)

    def _vigilar_sesion(self):
        """Cada segundo: actualiza el semáforo (hace cuánto respondió VUR). Cada 15 s, si no hay
        proceso en curso, revisa si el usuario cerró Chrome."""
        self._tics = getattr(self, "_tics", 0) + 1
        try:
            if self._inicio_proceso and not self._fin_proceso:
                self.lbl_tiempo.configure(text=self._texto_tiempo())
            ocupado = bool(self.hilo and self.hilo.is_alive())
            if (self._tics % 15 == 0 and not ocupado and self.cliente and self.semaforo.estado != "cerrada"
                    and not self.cliente.vivo()):
                self.cliente.driver = None
                self._estado_sesion("cerrada")
            elif self.semaforo.estado in ("activa", "inactiva") and self._ultima_respuesta:
                segundos = int((datetime.now() - self._ultima_respuesta).total_seconds())
                consultas = self.cliente.consultas if self.cliente else 0
                if segundos >= AVISO_INACTIVIDAD_MIN * 60:
                    self.semaforo.fijar("inactiva", f"Sin actividad hace {segundos // 60} min: puede pedir "
                                                    "ingresar de nuevo")
                else:
                    hace = f"{segundos} s" if segundos < 60 else f"{segundos // 60} min {segundos % 60:02d} s"
                    self.semaforo.fijar("activa", f"Respondió hace {hace} · {consultas} consultas en este proceso")
        finally:
            self.root.after(1000, self._vigilar_sesion)

    def _obtener_cliente(self):
        """Reutiliza el Chrome abierto (y su sesión) o prepara uno nuevo."""
        if self.cliente and self.cliente.vivo():
            self.cliente.nueva_ejecucion()
            return self.cliente, self.semaforo.estado in ("activa", "inactiva", "pestana")
        self.cliente = VURClient(self.log_hilo, self._notificar_sesion)
        CONECTOR.avisar = self.log_hilo
        if CONECTOR.conectado():
            # Hay VUR abierto en una pestaña del Chrome del usuario: se usa esa. Quien llama
            # verifica la sesión (sesion_vigente, sin cupo) y solo pide ingresar si venció.
            self.cliente.modo, self.cliente.driver, self.cliente._proceso = "conector", CONECTOR, None
            CONECTOR.set_script_timeout(TIMEOUT_API)
            self.log_hilo("VUR está abierto en una pestaña de su Chrome: se usará esa pestaña.")
            return self.cliente, True
        return self.cliente, False

    def _confirmar_modo_chrome(self):
        """Antes de consultar: si no se ve VUR en el Chrome del usuario y el conector nunca se
        instaló, lo explica y ofrece instalarlo (una vez por sesión del programa)."""
        if (CONECTOR.conectado() or conector_conocido() or getattr(self, "_ventana_aparte_ok", False)
                or (self.cliente and self.cliente.vivo())):
            return True
        respuesta = messagebox.askyesnocancel(
            "VUR en su Chrome",
            "No se detecta VUR abierto en su Chrome.\n\n"
            "Para que el programa use una pestaña de su Chrome (sin abrir una ventana aparte) hay que "
            "instalar una sola vez el «Conector VUR».\n\n"
            "Sí: instalar el conector ahora.\n"
            "No: continuar con una ventana de Chrome aparte.\n"
            "Cancelar: no hacer nada.", parent=self.root)
        if respuesta is None:
            return False
        if respuesta:
            self._instalar_conector()
            return False
        self._ventana_aparte_ok = True
        return True

    def _mostrar_vista(self, indice):
        (self.vista_tabla if indice == 0 else self.vista_log).tkraise()

    # --- Registro, progreso y tabla ---------------------------------------------

    def _log(self, mensaje):
        linea = f"[{datetime.now():%H:%M:%S}] {mensaje}"
        self.txt_log.configure(state="normal")
        self.txt_log.insert("end", linea + "\n")
        self.txt_log.see("end")
        self.txt_log.configure(state="disabled")
        # Copia en archivo, para soporte: si algo falla, el registro queda aunque se cierre la ventana.
        try:
            ARCHIVO_REGISTRO.parent.mkdir(parents=True, exist_ok=True)
            if ARCHIVO_REGISTRO.exists() and ARCHIVO_REGISTRO.stat().st_size > 2_000_000:
                os.replace(ARCHIVO_REGISTRO, ARCHIVO_REGISTRO.with_suffix(".anterior.log"))
            with open(ARCHIVO_REGISTRO, "a", encoding="utf-8") as f:
                f.write(f"{datetime.now():%Y-%m-%d} {linea}\n")
        except OSError:
            pass

    def log_hilo(self, mensaje):
        self.cola.put(("log", mensaje))

    def _en_ejecucion(self, activo):
        estado = "disabled" if activo else "normal"
        for b in (self.btn_seleccionar, self.btn_iniciar, self.btn_guardar, self.btn_comparar, self.btn_una):
            b.configure(state=estado)
        self.txt_una.configure(state=estado)
        self.chk_forzar.configure(state=estado)
        self.btn_detener.configure(state="normal" if activo else "disabled")

    def _sumar_contador(self, estado, delta):
        if estado in self.contadores:
            chip = self.contadores[estado]
            chip.fijar(chip.valor + delta)

    def _texto_revisar(self):
        self.lbl_revisar.configure(
            text=f"⚑ {self.n_revisar} {'requiere' if self.n_revisar == 1 else 'requieren'} revisión del profesional"
            if self.n_revisar else "")

    def _reiniciar_vista(self):
        self.tabla.delete(*self.tabla.get_children())
        self._fila_marcada = None
        for chip in self.contadores.values():
            chip.fijar(0)
        self.lbl_tiempo.configure(text="")
        self.progreso.fijar(0, len(self.df))
        self.lbl_progreso.configure(text=f"0 de {len(self.df)} matrículas")
        self.lbl_consultas.configure(text="")
        self.n_revisar = 0
        self._texto_revisar()
        self.lbl_vacio.configure(text=f"Archivo listo: {len(self.df)} matrículas.\n"
                                      "Pulse «Iniciar consultas» (paso 2) para comenzar.")
        self.lbl_vacio.place(relx=0.5, rely=0.45, anchor="center")

    def _agregar_fila(self, reg):
        self.lbl_vacio.place_forget()
        estado = reg.get("Estado", "")
        valores = valores_tabla(reg)
        iid = self.tabla.insert("", "end", values=valores, tags=(estado,) if estado in ESTILO_ESTADO else ())
        self.tabla.see(iid)
        self._sumar_contador(estado, 1)
        if reg.get("Confiabilidad") == CONFIABILIDAD_REVISAR:
            self.n_revisar += 1
            self._texto_revisar()

    def _actualizar_fila(self, indice, anterior, nuevo):
        """Reemplaza una fila de la tabla tras la segunda pasada y ajusta los contadores."""
        hijos = self.tabla.get_children()
        if indice >= len(hijos):
            return
        estado = nuevo.get("Estado", "")
        etiquetas = (estado,) if estado in ESTILO_ESTADO else ()
        if self._fila_marcada and self._fila_marcada[0] == hijos[indice]:
            self._fila_marcada = (hijos[indice], etiquetas)  # conserva el resaltado de selección
            etiquetas = ("seleccion",)
        self.tabla.item(hijos[indice], values=valores_tabla(nuevo),
                        tags=etiquetas)
        for reg, delta in ((anterior, -1), (nuevo, 1)):
            self._sumar_contador(reg.get("Estado", ""), delta)
            if reg.get("Confiabilidad") == CONFIABILIDAD_REVISAR:
                self.n_revisar += delta
        self._texto_revisar()

    def _ver_detalle(self, _evento=None):
        sel = self.tabla.selection()
        if not sel:
            return
        indice = self.tabla.index(sel[0])
        with self.lock:
            if indice >= len(self.resultados):
                return
            reg = dict(self.resultados[indice])
        self._ventana_detalle(reg)

    def _ventana_detalle(self, reg, para_guardar=False):
        """Ventana con el detalle de un resultado. para_guardar: consulta individual (botón Guardar Excel)."""
        c = COLOR
        ven = tk.Toplevel(self.root)
        ven.title(f"Detalle {reg.get('Matricula_Limpia', '')}")
        ven.geometry("860x600")
        ven.configure(bg=c["blanco"])
        cab = tk.Frame(ven, bg=c["blanco"])
        cab.pack(fill="x", padx=24, pady=(16, 12))
        tk.Label(cab, text=f"{reg.get('Matricula_Limpia', '')}  ·  {reg.get('Municipio', '')}", bg=c["blanco"],
                 fg=c["verde_oscuro"], font=self.f_titulo).pack(anchor="w")
        linea = tk.Frame(cab, bg=c["blanco"])
        linea.pack(anchor="w", pady=(6, 0))
        estado = reg.get("Estado", "")
        _, color, fondo = ESTILO_ESTADO.get(estado, ("", c["texto"], "#ECEFED"))
        tk.Label(linea, text=f"  {estado or '—'}  ", bg=fondo, fg=color, font=self.f_pequena_negrita,
                 pady=3).pack(side="left")
        confiab = reg.get("Confiabilidad", "")
        tk.Label(linea, text=f"Confiabilidad: {confiab or '—'}", bg=c["blanco"],
                 fg="#A3570A" if confiab == CONFIABILIDAD_REVISAR else c["texto_suave"],
                 font=self.f_pequena_negrita).pack(side="left", padx=(12, 0))
        tk.Label(cab, text=conclusion(reg), bg=c["blanco"], fg=color, font=self.f_subtitulo_negrita,
                 justify="left", wraplength=800).pack(anchor="w", pady=(8, 0))
        tk.Frame(ven, bg=c["verde"], height=2).pack(fill="x")
        if para_guardar:
            pie = tk.Frame(ven, bg=c["blanco"])
            pie.pack(side="bottom", fill="x", padx=24, pady=10)
            self._boton(pie, "Guardar Excel", lambda: self._guardar_una(reg, ven), "primario",
                        ayuda="Guarda este resultado en un Excel con el formato institucional.").pack(side="right")
            self._boton(pie, "Cerrar", ven.destroy).pack(side="right", padx=(0, 8))
            tk.Frame(ven, bg=c["linea"], height=1).pack(side="bottom", fill="x")
        marco = tk.Frame(ven, bg=c["blanco"])
        marco.pack(fill="both", expand=True)
        txt = tk.Text(marco, wrap="word", font=self.f_texto, relief="flat", bd=0, padx=24, pady=10,
                      bg=c["blanco"], fg=c["texto"], highlightthickness=0, spacing1=1, spacing3=1)
        barra = ttk.Scrollbar(marco, orient="vertical", command=txt.yview)
        txt.configure(yscrollcommand=barra.set)
        txt.pack(side="left", fill="both", expand=True)
        barra.pack(side="right", fill="y")
        txt.tag_configure("t", font=self.f_pequena_negrita, foreground=c["verde"], spacing1=14, spacing3=4)
        txt.tag_configure("n", foreground=c["texto_suave"])
        txt.insert("end", "DATOS DEL PREDIO\n", "t")
        for campo, nombre in (("Matricula_VUR", "Matrícula en VUR"), ("Departamento", "Departamento"),
                              ("Municipio", "Municipio"), ("Direccion_Inmueble", "Dirección"),
                              ("Tipo_Predio", "Tipo de predio"), ("Referencia_Catastral", "Referencia catastral"),
                              ("Nupre", "NUPRE"), ("Estado_Folio", "Estado del folio"),
                              ("Fecha_Apertura_Folio", "Apertura del folio"), ("Matriculas_Matriz", "Matrículas matriz"),
                              ("Clasificacion_Municipio", "Clasificación del municipio"),
                              ("Total_Propietarios", "Número de propietarios"),
                              ("Fecha_Consulta", "Fecha de la consulta")):
            txt.insert("end", f"{nombre}: ", "n")
            txt.insert("end", f"{reg.get(campo, '') or '—'}\n")
        for campo, titulo in (("Notas_Proceso", "Cómo se obtuvo el resultado"),
                              ("Traslado_Circulo", "Traslado de círculo registral"),
                              ("Resultado_Matricula_Actual", "Resultado de la matrícula actual (traslado)"),
                              ("Fuente", "Fuente del resultado"),
                              ("Motivos_Revision", "Por qué requiere revisión"),
                              ("Segunda_Pasada", "Segunda pasada"),
                              ("Propietarios_Actuales", "Propietarios actuales"),
                              ("Participacion_Propietarios", "Participación de cada propietario"),
                              ("Propietario_Gravado", "Propietario gravado"),
                              ("Detalle_Valorizacion", "Anotación de valorización"),
                              ("Observaciones", "Anotaciones completas"),
                              ("Afectaciones_Valorizacion", "Afectaciones por valorización (no definen el paz y salvo)"),
                              ("Valorizacion_Otros_Entes", "Valorización municipal (informativa: no corresponde a la Gobernación)"),
                              ("Cadena_Revisada", "Cadena de matrices revisada"),
                              ("Proyectos_Municipio", "Proyectos del municipio")):
            valor = str(reg.get(campo, "") or "—")
            if campo == "Cadena_Revisada":
                valor = valor.replace(" -> ", "\n→ ")
            txt.insert("end", titulo.upper() + "\n", "t")
            txt.insert("end", valor + "\n")
        txt.configure(state="disabled")
        colorear_barra_titulo(ven)

    # --- Consulta de una sola matrícula ----------------------------------------

    def _poner_marcador_una(self):
        if not self.txt_una.get():
            self.txt_una.insert(0, self._marcador_una)
            self.txt_una.configure(fg=COLOR["texto_suave"])

    def _quitar_marcador_una(self, _evento=None):
        if self.txt_una.cget("fg") == COLOR["texto_suave"]:
            self.txt_una.delete(0, "end")
            self.txt_una.configure(fg=COLOR["texto"])

    def consultar_una(self):
        if self.hilo and self.hilo.is_alive():
            return
        texto = "" if self.txt_una.cget("fg") == COLOR["texto_suave"] else self.txt_una.get().strip()
        if not texto:
            messagebox.showinfo("Consultar una matrícula", "Escriba la matrícula (por ejemplo 035-457).",
                                parent=self.root)
            self.txt_una.focus_set()
            return
        limpia = limpiar_matricula(texto)
        if not separar_matricula(limpia):
            sugerida = sugerir_matricula(texto)
            if not (sugerida and messagebox.askyesno(
                    "Consultar una matrícula", f"«{texto}» no tiene el formato círculo-número.\n\n"
                    f"¿Quiso decir {sugerida}?", parent=self.root)):
                if not sugerida:
                    messagebox.showwarning("Consultar una matrícula", f"Formato de matrícula inválido: {texto}\n\n"
                                           "Escríbala como círculo-número, por ejemplo 035-457 o 01N-5202.",
                                           parent=self.root)
                return
            limpia = sugerida
            self.txt_una.delete(0, "end")
            self.txt_una.insert(0, limpia)
        if not self._confirmar_modo_chrome():
            return
        fila = pd.Series({"Matricula_Original": texto, "Matricula_Limpia": limpia})
        self.detener.clear()
        self._en_ejecucion(True)
        self._log(f"Consulta individual: {limpia}")
        self.hilo = threading.Thread(target=self._flujo_una, args=(fila,), daemon=True)
        self.hilo.start()

    def _flujo_una(self, fila):
        """Consulta una matrícula en VUR con las mismas reglas del proceso por lotes y la guarda en el histórico."""
        import time
        cliente, sesion_vur = self._obtener_cliente()
        try:
            if sesion_vur and not cliente.sesion_vigente():
                self.log_hilo("La sesión de VUR abierta ya no está activa: hay que ingresar de nuevo.")
                sesion_vur = False
            if not sesion_vur:
                if not self._iniciar_sesion(cliente):
                    self.log_hilo("Consulta cancelada por el usuario.")
                    return
                cliente.renovada = datetime.now()
            else:
                cliente.notificar("activa")
            try:
                self.historico.cargar()
            except Exception as e:  # noqa: BLE001
                self.log_hilo(f"Histórico no disponible: {type(e).__name__}: {e}")
            self._previo = dict(self.historico.ultimo)  # para avisar si cambió respecto a una consulta anterior
            registro = self._consultar_y_registrar(cliente, fila)
            if necesita_segunda_pasada(registro) and not self.detener.is_set():
                self.log_hilo(f"{fila['Matricula_Limpia']}: respuesta incompleta de VUR; se repite en 10 s.")
                time.sleep(10)
                registro = self._consultar_y_registrar(cliente, fila, registro)
            self.log_hilo(f"Consulta individual {fila['Matricula_Limpia']}: {registro.get('Estado')} "
                          f"({cliente.consultas} peticiones a VUR)")
            self.cola.put(("una", registro))
        except ProcesoDetenido:
            self.log_hilo("Consulta individual detenida.")
        except LimiteDiario as e:
            self.log_hilo(f"Consulta detenida: {e}")
            self.cola.put(("info", str(e)))
        except NavegadorCerrado as e:
            self.log_hilo(f"Consulta interrumpida: {e}")
        except PerfilChromeOcupado as e:
            self.cola.put(("info", str(e)))
        except Exception as e:  # noqa: BLE001
            self.log_hilo(f"Error en la consulta individual: {type(e).__name__}: {mensaje_corto(e)}")
        finally:
            if not cliente.vivo():
                cliente.cerrar_navegador()
            try:
                self.historico.exportar_excel()
            except Exception:  # noqa: BLE001 - el Excel del histórico es solo para leer
                pass
            self.cola.put(("fin", None))

    def _guardar_una(self, reg, ventana):
        sugerido = f"consulta_{reg.get('Matricula_Limpia', 'matricula')}_{datetime.now():%Y%m%d_%H%M}.xlsx"
        ruta = filedialog.asksaveasfilename(parent=ventana, title="Guardar consulta", defaultextension=".xlsx",
                                            initialdir=str(CARPETA_CONSULTAS), initialfile=sugerido,
                                            filetypes=[("Excel", "*.xlsx")])
        if not ruta:
            return
        try:
            exportar_excel([reg], Path(ruta))
        except Exception as e:  # noqa: BLE001
            messagebox.showerror("Guardar consulta", f"No se pudo guardar (¿está abierto en Excel?):\n{e}",
                                 parent=ventana)
            return
        self._log(f"Consulta individual guardada: {ruta}")
        messagebox.showinfo("Guardar consulta", f"Guardado en:\n{ruta}", parent=ventana)

    def _procesar_cola(self):
        try:
            while True:
                tipo, dato = self.cola.get_nowait()
                if tipo == "log":
                    self._log(dato)
                elif tipo == "sesion":
                    self._estado_sesion(dato)
                elif tipo == "version":
                    self._ofrecer_actualizacion(*dato)
                elif tipo == "progreso":
                    hechas, consultas, reutilizadas, del_historico = dato
                    total = len(self.df) if self.df is not None else 0
                    self._hechas = hechas
                    self.progreso.fijar(hechas, total)
                    self.lbl_progreso.configure(text=f"{hechas} de {total} matrículas")
                    self.lbl_consultas.configure(
                        text=f"{del_historico} del histórico · {consultas} consultas a VUR · "
                             f"{reutilizadas} reutilizadas")
                elif tipo == "resultado":
                    self._agregar_fila(dato)
                elif tipo == "actualizar":
                    self._actualizar_fila(*dato)
                elif tipo == "estado":
                    self.lbl_progreso.configure(text=dato)
                elif tipo == "confirmar":
                    mensaje, evento, respuesta = dato
                    respuesta["ok"] = messagebox.askokcancel("VUR", mensaje, parent=self.root)
                    evento.set()
                elif tipo == "info":
                    messagebox.showinfo("VUR", dato, parent=self.root)
                elif tipo == "una":
                    self._ventana_detalle(dato, para_guardar=True)
                elif tipo == "fin":
                    self._en_ejecucion(False)
                    if self._inicio_proceso and not self._fin_proceso:
                        self._fin_proceso = datetime.now()
                        self.lbl_tiempo.configure(text=self._texto_tiempo())
                        self._log(f"Tiempo del proceso: {self._texto_tiempo()}")
        except queue.Empty:
            pass
        self.root.after(100, self._procesar_cola)

    def _esperar_confirmacion(self, mensaje):
        """Llamado desde el hilo de trabajo: muestra el diálogo en el hilo principal y espera."""
        evento, respuesta = threading.Event(), {}
        self.cola.put(("confirmar", (mensaje, evento, respuesta)))
        while not evento.wait(0.5):
            if self.detener.is_set():
                return False
        return respuesta.get("ok", False)

    # --- Acciones de botones ------------------------------------------------

    def seleccionar_excel(self):
        ruta = filedialog.askopenfilename(filetypes=[("Excel", "*.xlsx *.xls")], initialdir=str(CARPETA_CONSULTAS),
                                          title="Excel de matrículas")
        if not ruta:
            return
        try:
            df = leer_excel(ruta)
        except Exception as e:
            messagebox.showerror("Error", f"No se pudo leer el archivo:\n{type(e).__name__}: {e}")
            return
        self.df, self.ruta_excel = df, Path(ruta)
        with self.lock:
            self.resultados = []
        repetidas = int(df["Matricula_Limpia"].duplicated().sum())
        extra = f" · {repetidas} repetidas" if repetidas else ""
        unicas = list(dict.fromkeys(df["Matricula_Limpia"]))
        en_historico = [m for m in unicas if self.historico.buscar(m)]
        vigentes = [m for m in en_historico if evaluar_historico(self.historico.buscar(m))[0]]
        hist = f" · {len(en_historico)} en histórico ({len(vigentes)} vigentes)" if en_historico else ""
        self.lbl_archivo.configure(text=f"{self.ruta_excel.name} · {len(df)} matrículas{extra}{hist}")
        self._reiniciar_vista()
        self._log(f"Archivo cargado: {self.ruta_excel.name} ({len(df)} matrículas{extra}{hist})")
        if en_historico:
            self._avisar_historico(en_historico, vigentes)

    def _avisar_historico(self, en_historico, vigentes):
        lista = ", ".join(en_historico[:12]) + (" …" if len(en_historico) > 12 else "")
        texto = (f"{len(en_historico)} matrícula(s) de este archivo ya fueron consultadas antes:\n{lista}\n\n"
                 f"• {len(vigentes)} tienen un resultado vigente (menos de {VIGENCIA_HISTORICO_DIAS} días, "
                 "confiabilidad ALTA): se tomarán del histórico sin consultar VUR.\n"
                 f"• {len(en_historico) - len(vigentes)} se consultarán de nuevo (resultado antiguo o que "
                 "requería revisión).\n\n"
                 "Para consultarlas todas en VUR, marque «Forzar consulta en VUR».\n\n"
                 f"¿Abrir ahora el Excel del histórico ({self.historico.archivo_excel.name})?")
        if messagebox.askyesno("Matrículas ya consultadas", texto, parent=self.root):
            if not self.historico.archivo_excel.exists():
                self.historico.exportar_excel()
            try:
                os.startfile(self.historico.archivo_excel)  # solo Windows
            except (AttributeError, OSError) as e:
                self._log(f"No se pudo abrir el histórico: {type(e).__name__}")

    def _validar_carga(self):
        if self.df is None or self.df.empty:
            messagebox.showwarning("VUR", "Primero cargue un Excel con matrículas.")
            return False
        return not (self.hilo and self.hilo.is_alive())

    def iniciar(self):
        if not self._validar_carga() or not self._confirmar_modo_chrome():
            return
        self.detener.clear()
        self._forzar = self.forzar_vur.get()  # se lee aquí: las variables de Tk no se tocan desde el hilo
        with self.lock:
            self.resultados = []
        self._reiniciar_vista()
        self._inicio_proceso, self._fin_proceso, self._hechas = datetime.now(), None, 0
        self._en_ejecucion(True)
        self.hilo = threading.Thread(target=self._flujo_consultas, daemon=True)
        self.hilo.start()

    def diagnosticar(self):
        if self.hilo and self.hilo.is_alive():
            return
        sugerida = "" if self.df is None else next((m for m in self.df["Matricula_Limpia"] if separar_matricula(m)), "")
        texto = simpledialog.askstring("Diagnóstico VUR", "Matrícula a diagnosticar:",
                                       initialvalue=sugerida, parent=self.root)
        if not texto:
            return
        partes = separar_matricula(limpiar_matricula(texto))
        if not partes:
            messagebox.showwarning("VUR", f"Formato de matrícula inválido: {texto}")
            return
        self.detener.clear()
        self._en_ejecucion(True)
        self.hilo = threading.Thread(target=self._flujo_diagnostico, args=(partes,), daemon=True)
        self.hilo.start()

    def solicitar_detener(self):
        self.detener.set()
        self._log("Detención solicitada: se detendrá al terminar la matrícula actual.")

    def guardar(self):
        with self.lock:
            datos = list(self.resultados)
        if not datos:
            messagebox.showinfo("VUR", "No hay resultados para guardar.")
            return
        sugerido = f"{self.ruta_excel.stem}_resultados.xlsx" if self.ruta_excel else "resultados_vur.xlsx"
        ruta = filedialog.asksaveasfilename(defaultextension=".xlsx", initialfile=sugerido,
                                            filetypes=[("Excel", "*.xlsx")])
        if not ruta:
            return
        try:
            exportar_excel(datos, ruta, self._texto_tiempo())
            self._log(f"Resultados guardados en {ruta}")
        except Exception as e:
            messagebox.showerror("Error", f"No se pudo guardar (¿está abierto en Excel?):\n{type(e).__name__}: {e}")

    def comparar(self):
        tipos = [("Excel", "*.xlsx")]
        ruta_ahora = filedialog.askopenfilename(title="1 de 2: resultado NUEVO", filetypes=tipos,
                                                initialdir=str(CARPETA_CONSULTAS), parent=self.root)
        if not ruta_ahora:
            return
        ruta_antes = filedialog.askopenfilename(title="2 de 2: resultado ANTERIOR (mismo lote)", filetypes=tipos,
                                                initialdir=str(Path(ruta_ahora).parent), parent=self.root)
        if not ruta_antes:
            return
        if Path(ruta_antes).resolve() == Path(ruta_ahora).resolve():
            messagebox.showwarning("Comparar", "Eligió el mismo archivo dos veces.", parent=self.root)
            return
        salida = Path(ruta_ahora).with_name(f"comparacion_{Path(ruta_ahora).stem}_vs_{Path(ruta_antes).stem}.xlsx")
        try:
            r = comparar_resultados(ruta_antes, ruta_ahora, salida)
        except ValueError as e:
            messagebox.showwarning("Comparar", str(e), parent=self.root)
            return
        except Exception as e:  # archivo abierto en Excel, dañado, etc.
            messagebox.showerror("Comparar", f"No se pudo comparar:\n{type(e).__name__}: {e}", parent=self.root)
            return
        self._log(f"Comparación guardada en {salida}")
        texto = (f"Matrículas en ambos: {r['comunes']}\nSin cambios: {r['iguales']}\n"
                 f"Con cambios: {r['con_cambios']} (cambió el estado en {r['cambio_estado']})\n"
                 f"Solo en el anterior: {r['solo_antes']} · solo en el nuevo: {r['solo_ahora']}\n\n"
                 f"Archivo: {salida.name}\n\n¿Abrirlo ahora?")
        if messagebox.askyesno("Comparación lista", texto, parent=self.root):
            try:
                import os
                os.startfile(salida)  # solo Windows
            except (AttributeError, OSError):
                pass

    def _al_cerrar(self):
        if self.hilo and self.hilo.is_alive():
            if not messagebox.askokcancel("VUR", "Hay un proceso en curso. ¿Cerrar de todos modos?\n"
                                                 "Se guardará el parcial con lo consultado hasta ahora."):
                return
            self.detener.set()
            self.hilo.join(timeout=5)
        if self.cliente:
            self.cliente.cerrar_navegador()  # evita dejar Chrome abierto al cerrar la ventana
        CONECTOR.detener()
        self.root.destroy()

    # --- Hilo de trabajo ----------------------------------------------------

    def _iniciar_sesion(self, cliente):
        if not cliente.vivo():
            self.log_hilo("Iniciando Chrome...")
            cliente.iniciar_navegador()
        else:
            cliente.notificar("esperando")
        cliente.abrir_inicio()
        return self._esperar_confirmacion(
            "Inicie sesión en VUR en la ventana de Chrome (incluido el captcha).\n\n"
            "Pulse Aceptar cuando haya ingresado."
        )

    def _guardar_parcial(self):
        with self.lock:
            datos = list(self.resultados)
        if not datos or not self.ruta_excel:
            return
        ruta = self.ruta_excel.with_name(f"{self.ruta_excel.stem}_resultados_parcial.xlsx")
        try:
            exportar_excel(datos, ruta, self._texto_tiempo())
            self.log_hilo(f"Guardado parcial: {ruta.name} ({len(datos)} registros)")
        except Exception as e:
            self.log_hilo(f"No se pudo guardar el parcial (¿está abierto en Excel?): {type(e).__name__}: {e}")

    def _flujo_consultas(self):
        cliente, sesion_vur = self._obtener_cliente()
        if sesion_vur:
            # Antes de un proceso largo se confirma que la sesión sigue viva, para no descubrirlo a mitad.
            if cliente.sesion_vigente():
                self.log_hilo("Se reutiliza la sesión de VUR abierta en Chrome (verificada).")
                cliente.notificar("activa")
            else:
                self.log_hilo("La sesión de VUR abierta ya no está activa: hay que ingresar de nuevo.")
                sesion_vur = False
        self.n_historico = 0
        try:
            self.historico.cargar()  # puede haber consultas nuevas de otra ventana o funcionario
        except Exception as e:  # noqa: BLE001
            self.log_hilo(f"Histórico no disponible: {type(e).__name__}: {e}")
        self._previo = dict(self.historico.ultimo)  # foto del histórico antes de este proceso
        if self._forzar:
            self.log_hilo("Forzar consulta en VUR: no se usa el histórico en este proceso.")
        try:
            for i, fila in self.df.iterrows():
                if self.detener.is_set():
                    raise ProcesoDetenido()
                resultado = None if self._forzar else self._desde_historico(fila)
                if resultado is None:
                    if not sesion_vur:  # Chrome se abre solo si de verdad hay que consultar VUR
                        if not self._iniciar_sesion(cliente):
                            self.log_hilo("Proceso cancelado por el usuario.")
                            return
                        sesion_vur = True
                        cliente.renovada = datetime.now()
                    elif (datetime.now() - cliente.renovada).total_seconds() >= RENOVAR_SESION_MIN * 60:
                        self.log_hilo("Renovación preventiva de la sesión de VUR (recarga de la página de inicio).")
                        if not cliente.sesion_vigente() and not self._iniciar_sesion(cliente):
                            raise ProcesoDetenido()
                    resultado = self._consultar_y_registrar(cliente, fila)
                else:
                    self.n_historico += 1
                with self.lock:
                    self.resultados.append(resultado)
                self.cola.put(("resultado", resultado))
                self.cola.put(("progreso", (i + 1, cliente.consultas, cliente.consultas_cache, self.n_historico)))
                if (i + 1) % GUARDADO_PARCIAL_CADA == 0:
                    self._guardar_parcial()
            if sesion_vur:
                self._segunda_pasada(cliente)
            self.log_hilo(f"Consultas finalizadas: {self.n_historico} tomadas del histórico, {cliente.consultas} "
                          f"peticiones a VUR, {cliente.consultas_cache} respuestas reutilizadas.")
            with self.lock:
                por_revisar = sum(1 for x in self.resultados if x.get("Confiabilidad") == CONFIABILIDAD_REVISAR)
            del_hist = (f"{self.n_historico} matrícula(s) se tomaron del histórico sin consultar VUR "
                        "(columna Fuente).\n\n") if self.n_historico else ""
            duracion = resumen_tiempo(self._inicio_proceso, len(self.df), len(self.df), datetime.now()) \
                if self._inicio_proceso else ""
            self.cola.put(("info", f"Consultas finalizadas. {duracion}.\n\n{del_hist}{por_revisar} matrícula(s) requieren "
                                   "revisión del profesional (columna Confiabilidad = REVISAR).\n\n"
                                   "Use 'Guardar Excel' para guardar los resultados."))
        except ProcesoDetenido:
            self.log_hilo("Proceso detenido.")
        except LimiteDiario as e:
            self.log_hilo(f"Proceso detenido: {e}")
            self.cola.put(("info", f"{e}\nLos resultados obtenidos se guardaron en el archivo parcial."))
        except NavegadorCerrado as e:
            self.log_hilo(f"Proceso interrumpido: {e}")
        except PerfilChromeOcupado as e:
            self.log_hilo("No se inició: hay un Chrome abierto con el perfil de VUR fuera del programa.")
            self.cola.put(("info", str(e)))
        except Exception as e:
            self.log_hilo(f"Error general: {type(e).__name__}: {mensaje_corto(e)}")
        finally:
            self._guardar_parcial()
            # Chrome queda abierto para reutilizar la sesión en el siguiente proceso;
            # se cierra al cerrar la ventana del programa.
            if not cliente.vivo():
                cliente.cerrar_navegador()
            if self.historico.exportar_excel():
                self.log_hilo(f"Histórico actualizado: {self.historico.archivo_excel}")
            self.cola.put(("fin", None))

    def _desde_historico(self, fila):
        """Resultado tomado del histórico si es reutilizable; None si hay que consultar VUR."""
        previo = self._previo.get(fila["Matricula_Limpia"])
        reutilizable, explicacion = evaluar_historico(previo)
        if not reutilizable:
            if explicacion:
                self.log_hilo(f"{fila['Matricula_Limpia']}: {explicacion}")
            return None
        registro = {c: previo.get(c, "") for c in COLUMNAS_SALIDA}
        registro.update(Matricula_Original=fila["Matricula_Original"], Fuente=f"Histórico: {explicacion}")
        self.log_hilo(f"{fila['Matricula_Limpia']}: tomada del histórico ({explicacion}) -> {registro['Estado']}")
        return registro

    def _consultar_y_registrar(self, cliente, fila, anterior=None):
        """Consulta VUR, compara con la consulta anterior (si la hay) y guarda en el histórico.

        anterior: resultado de la primera pasada, cuando esta es la segunda pasada.
        """
        nuevo = self._procesar_matricula(cliente, fila)
        nuevo.update(Fuente="VUR", Funcionario=self.usuario, Equipo=self.equipo)
        if anterior is not None:
            nuevo["Segunda_Pasada"] = (f"Consultada de nuevo: se confirmó {nuevo['Estado']}"
                                       if nuevo["Estado"] == anterior["Estado"] else
                                       f"Consultada de nuevo: cambió de {anterior['Estado']} a {nuevo['Estado']}")
        previo = self._previo.get(nuevo["Matricula_Limpia"])
        if previo and previo.get("Estado") == "SIN DATOS EN VUR" and nuevo.get("Estado") == "SIN DATOS EN VUR":
            fecha = _fecha_registro(previo)
            nuevo["Motivos_Revision"] = "; ".join(x for x in (
                nuevo.get("Motivos_Revision"), "Tampoco tuvo datos en la consulta del "
                f"{fecha:%d/%m/%Y}" if fecha else "Tampoco tuvo datos en la consulta anterior") if x) + \
                ": probablemente el número no existe en VUR; verifique la matrícula"
        if previo and previo.get("Estado") in ESTADOS_VALIDOS and nuevo.get("Estado") in ESTADOS_VALIDOS \
                and previo["Estado"] != nuevo["Estado"]:
            fecha = _fecha_registro(previo)
            cambio = (f"Cambió respecto a la consulta del {fecha:%d/%m/%Y} " if fecha else
                      "Cambió respecto a la consulta anterior ") + f"({previo['Estado']} -> {nuevo['Estado']})"
            if previo.get("Version_Reglas") == VERSION_REGLAS:
                # Mismas reglas y otro resultado: VUR cambió (inscripción nueva). Lo debe ver el profesional.
                nuevo["Motivos_Revision"] = "; ".join(x for x in (nuevo.get("Motivos_Revision"), cambio) if x)
                nuevo["Confiabilidad"] = CONFIABILIDAD_REVISAR
            else:
                nuevo["Notas_Proceso"] = "; ".join(x for x in (nuevo.get("Notas_Proceso"),
                                                               cambio + " por cambio de reglas del programa") if x)
        try:
            self.historico.agregar(nuevo)
        except OSError as e:
            self.log_hilo(f"No se pudo guardar en el histórico: {type(e).__name__}: {e}")
        return nuevo

    def _segunda_pasada(self, cliente):
        """Vuelve a consultar las matrículas con resultado dudoso por fallas de VUR."""
        import time
        with self.lock:
            pendientes = [i for i, r in enumerate(self.resultados) if necesita_segunda_pasada(r)]
        if not pendientes:
            return
        self.log_hilo(f"Segunda pasada: {len(pendientes)} matrícula(s) con respuesta incompleta de VUR. "
                      f"Se reintentan en {ESPERA_SEGUNDA_PASADA} s.")
        self.cola.put(("estado", f"Segunda pasada en {ESPERA_SEGUNDA_PASADA} s: {len(pendientes)} matrícula(s)…"))
        for _ in range(ESPERA_SEGUNDA_PASADA):
            if self.detener.is_set():
                raise ProcesoDetenido()
            time.sleep(1)
        for n, i in enumerate(pendientes, 1):
            if self.detener.is_set():
                raise ProcesoDetenido()
            with self.lock:
                anterior = dict(self.resultados[i])
            self.cola.put(("estado", f"Segunda pasada: {n} de {len(pendientes)}"))
            nuevo = self._consultar_y_registrar(cliente, self.df.iloc[i], anterior)
            self.log_hilo(f"{nuevo['Matricula_Limpia']}: {nuevo['Segunda_Pasada']}")
            with self.lock:
                self.resultados[i] = nuevo
            self.cola.put(("actualizar", (i, anterior, nuevo)))
        self._guardar_parcial()

    def _procesar_matricula(self, cliente, fila):
        original, limpia = fila["Matricula_Original"], fila["Matricula_Limpia"]
        registro = {col: "" for col in COLUMNAS_SALIDA}
        registro.update(Matricula_Original=original, Matricula_Limpia=limpia, Intentos=0,
                        Version_Aplicativo=VERSION_APLICATIVO, Confiabilidad=CONFIABILIDAD_REVISAR)

        partes = separar_matricula(limpia)
        if not partes:
            sugerida = sugerir_matricula(original)
            pista = f"; ¿quiso decir {sugerida}? (el círculo parece estar al final): corrija el Excel" \
                if sugerida else ""
            registro.update(Estado="ERROR", Notas_Proceso="Formato de matrícula inválido" + pista,
                            Motivos_Revision="Formato de matrícula inválido" + pista,
                            Fecha_Consulta=f"{datetime.now():%Y-%m-%d %H:%M:%S}")
            self.log_hilo(f"{original}: formato inválido, se omite.")
            return registro
        circulo, numero = partes

        intentos, ultimo_error = 0, ""
        while intentos < MAX_INTENTOS:
            if self.detener.is_set():
                raise ProcesoDetenido()
            intentos += 1
            registro["Intentos"] = intentos
            self.log_hilo(f"{limpia}: intento {intentos}/{MAX_INTENTOS}")
            try:
                return self._consultar(cliente, circulo, numero, registro)
            except SesionExpirada:
                intentos -= 1  # la expiración de sesión no consume intentos
                cliente.abrir_inicio()
                cliente.notificar("vencida")
                if not self._esperar_confirmacion("La sesión de VUR expiró. Inicie sesión de nuevo y pulse Aceptar."):
                    raise ProcesoDetenido()
            except ERRORES_RECUPERABLES as e:
                ultimo_error = f"{type(e).__name__}: {mensaje_corto(e)}"
                self.log_hilo(f"{limpia}: {ultimo_error}")
                cliente.recuperar()

        registro.update(Estado="ERROR", Fecha_Consulta=f"{datetime.now():%Y-%m-%d %H:%M:%S}",
                        Motivos_Revision="La consulta a VUR falló; repetirla",
                        Notas_Proceso=f"Falló tras {MAX_INTENTOS} intentos. Último error: {ultimo_error}")
        return registro

    def _consultar(self, cliente, circulo, numero, registro):
        """Consulta la valorización y, sea cual sea el resultado, completa los datos del predio."""
        registro = self._consultar_valorizacion(cliente, circulo, numero, registro)
        if registro.get("Estado") not in ("SIN DATOS EN VUR", "ERROR"):
            try:
                completar_datos_predio(registro, cliente, circulo, numero)
            except (KeyError, ValueError, TypeError, AttributeError) as e:   # un dato raro no tumba la consulta
                self.log_hilo(f"{circulo}-{numero}: no se pudieron completar los datos del predio ({e})")
        return registro

    def _consultar_valorizacion(self, cliente, circulo, numero, registro):
        registro["Fecha_Consulta"] = f"{datetime.now():%Y-%m-%d %H:%M:%S}"
        registro["Version_Aplicativo"] = VERSION_APLICATIVO
        db = cliente.datos_basicos(circulo, numero)
        if not db:
            # VUR a veces responde vacío por una falla momentánea (024-0024613 respondió vacío
            # el 22/10/2026 y con datos el 23/10/2026). Se espera y se reintenta antes de concluir.
            import time
            for espera in (3, 10):
                self.log_hilo(f"{circulo}-{numero}: VUR respondió sin datos; reintento en {espera} s")
                time.sleep(espera)
                db = cliente.datos_basicos(circulo, numero)
                if db:
                    break
        if not db:
            registro.update(Estado="SIN DATOS EN VUR", Notas_Proceso="VUR no devolvió datos para la matrícula",
                            Confiabilidad=CONFIABILIDAD_REVISAR, Version_Aplicativo=VERSION_APLICATIVO,
                            Motivos_Revision="VUR no devolvió datos en 3 intentos: verificar la matrícula y "
                                             "consultarla manualmente (puede ser una falla temporal de VUR)")
            self.log_hilo(f"{circulo}-{numero}: sin datos en VUR")
            return dict(registro)

        campos = extraer_campos(db)
        municipio = campos["Municipio"]
        estado_mpio, etiqueta, info = clasificar_municipio(municipio)
        limite = fecha_limite_municipio(info)
        notas = [f"Hoja Proy x Mpio: {info['nota']}"] if info and info.get("nota") else []

        registro.update(campos)
        registro.update(
            Proyectos_Municipio=describir_proyectos(info),
            Fecha_Limite_Revision=f"{limite:%d/%m/%Y}" if limite else "",
        )

        estado_folio = normalizar(campos.get("Estado_Folio"))
        origen = origen_traslado(circulo, numero)
        if origen:
            registro["Traslado_Circulo"] = (f"Esta matrícula proviene del traslado de la {origen[0]} "
                                            f"({origen[1] or 'sin fecha'}, {origen[2].title()}): su historia anterior "
                                            "está en ese folio y también se revisa")
        trasladado = es_trasladado(estado_folio)
        if estado_folio and estado_folio != "ACTIVO":  # vacío = VUR no lo informa: se consulta por precaución
            registro.update(
                Clasificacion_Municipio=etiqueta or "SIN CLASIFICAR",
                Estado=ESTADO_TRASLADO if trasladado else ESTADO_FOLIO_NO_ACTIVO,
                Confiabilidad=CONFIABILIDAD_REVISAR if trasladado else CONFIABILIDAD_ALTA,
                Notas_Proceso="; ".join(notas + [f"Folio en estado {campos.get('Estado_Folio')} según VUR: no se "
                                                 "genera paz y salvo con este número; se leen sus anotaciones (no "
                                                 "se suben sus matrices)"]),
            )
            if trasladado:
                texto, actual = destino_traslado(circulo, numero)
                registro["Traslado_Circulo"] = texto
                registro["Motivos_Revision"] = ("Folio TRASLADADO a otro círculo registral: revisar a fondo el folio "
                                                "anterior y el actual")
                if actual:   # se analiza la matrícula actual con las reglas de siempre
                    partes = separar_matricula(actual)
                    try:
                        sub = self._consultar_valorizacion(cliente, partes[0], partes[1],
                                                           {c: "" for c in COLUMNAS_SALIDA})
                        registro["Resultado_Matricula_Actual"] = f"{actual}: {conclusion(sub)}"
                        registro["Cadena_Revisada"] = f"[matrícula actual] {sub.get('Cadena_Revisada', '')}"
                        if sub.get("Detalle_Valorizacion"):
                            registro["Notas_Proceso"] += f"; matrícula actual {actual}: {sub['Detalle_Valorizacion']}"
                    except (SesionExpirada, LimiteDiario, NavegadorCerrado, ProcesoDetenido):
                        raise
                    except Exception as e:  # noqa: BLE001 - el traslado igual queda marcado
                        registro["Resultado_Matricula_Actual"] = f"{actual}: no se pudo consultar ({mensaje_corto(e)})"
            self.log_hilo(f"{circulo}-{numero}: folio {campos.get('Estado_Folio')} -> se leen sus anotaciones (informativo)")
            # Los funcionarios consultan folios cerrados cuando son la matriz de otro (020-0027629,
            # 20/11/2026): sin leer sus anotaciones, no veían la valorización. 1 consulta más.
            ej = cliente.estado_juridico(circulo, numero)
            anotaciones = [parsear_anotacion(t) for t in (ej or {}).get("textoAnotaciones") or []]
            etiqueta_folio = f"{circulo}-{numero}"
            analisis, otras = separar_por_ente(analizar_folio(anotaciones))
            textos, detalle = [], []
            for a in list(analisis["valorizacion"]) + list(analisis["cancelaciones"]):
                marca = f" [cancelada por la anotación {a['cancelada_por']}]" if a.get("cancelada_por") else ""
                textos.append(f"{etiqueta_folio} - {a['texto']}{marca}")
                detalle.append(f"{etiqueta_folio} anotación {a['nro']} del {a['fecha']}: {a['especificacion']}{marca}"
                               f" [{ente_valorizacion(a)}]")
            if detalle:
                entes = {ente_valorizacion(a) for a in list(analisis["valorizacion"]) + list(analisis["cancelaciones"])}
                registro.update(
                    Ente_Valorizacion=", ".join("NACIONAL (INVIAS)" if e == ENTE_NACIONAL else e
                                                for e in (ENTE_DEPARTAMENTAL, ENTE_NACIONAL, ENTE_DESCONOCIDO)
                                                if e in entes),
                    Matricula_Con_Anotacion=etiqueta_folio, Nivel_Matriz=0,
                    Detalle_Valorizacion="\n".join(detalle),
                    Observaciones=recortar("\n\n".join(textos)),
                    Valorizacion_Folio_Cerrado=analisis["estado"],
                )
                registro["Notas_Proceso"] += (f"; sus anotaciones registran valorización ({analisis['estado']}): se "
                                              "informa porque este folio puede ser la matriz de otros")
            if otras:
                registro["Valorizacion_Otros_Entes"] = "\n".join(
                    f"{etiqueta_folio} anotación {a['nro']} del {a['fecha']}: {a['especificacion']} [{ente}]"
                    for a, ente in otras)
            return dict(registro)

        if estado_mpio in ESTADOS_SIN_CONSULTA:
            registro.update(
                Clasificacion_Municipio=etiqueta,
                Estado="NO GRAVADA" if estado_mpio == "000" else etiqueta,
                Confiabilidad=CONFIABILIDAD_ALTA if estado_mpio == "000" else CONFIABILIDAD_REVISAR,
                Motivos_Revision="" if estado_mpio == "000" else f"Municipio {etiqueta} en la hoja Proy x Mpio",
                Notas_Proceso="; ".join(notas + [f"Municipio {etiqueta} en {FUENTE_DATOS}; no se consultó estado jurídico"]),
            )
            self.log_hilo(f"{circulo}-{numero}: {registro['Estado']} | {municipio}")
            return dict(registro)

        motivos = []
        if estado_mpio is None:
            motivos.append("Municipio no está en la hoja Proy x Mpio")
        if estado_mpio == "CONDONADA":
            motivos.append("Municipio con proyecto condonado")
        if estado_mpio is None:
            etiqueta = "SIN CLASIFICAR"
            notas.append(f"Municipio '{municipio or 'no leído'}' no está en la hoja Proy x Mpio; se consultó por precaución")

        r = revisar_cadena(cliente, circulo, numero, db, limite, self.log_hilo)
        gravados, textos, detalle = [], [], []
        for a in r["valorizacion"]:
            if a["a"]:
                gravados.extend(limpiar_persona(p) for p in a["a"])
            else:
                # La anotación no nombra al propietario ("A:"). 1) Se toma el dueño a esa fecha:
                # la última adquisición anterior en el mismo folio. 2) Si el folio no tiene
                # compra anterior, el dueño de su matriz cuando el folio se abrió.
                personas, nro_adq = propietarios_en_fecha(r["anotaciones_folio"], a["nro"])
                desde_matriz = [] if personas else propietario_desde_matrices(
                    cliente, r["matricula"], r.get("datos_folio"), a["fecha"])
                if personas:
                    gravados.extend(f"{limpiar_persona(p)} (propietario según anotación {nro_adq})" for p in personas)
                    # Confirmado por el funcionario (25 de 25 casos correctos, 03/11/2026): queda como
                    # nota. La deducción desde la matriz y el propietario no identificado sí se revisan.
                    notas.append(f"Anotación {a['nro']} de {r['matricula']}: VUR no indica el propietario; se tomó "
                                 f"el de la adquisición anterior (anotación {nro_adq})")
                elif desde_matriz:
                    gravados.extend(desde_matriz)
                    motivos.append("Propietario gravado deducido de la matriz del folio (VUR no lo indica y el "
                                   "folio no tiene compra anterior): verificar")
                else:
                    motivos.append("Propietario gravado no identificado")
                    notas.append(f"Anotación {a['nro']} de {r['matricula']}: VUR no indica el propietario; "
                                 "no hay adquisición anterior en ese folio ni en su matriz")
            marca = f" [cancelada por la anotación {a['cancelada_por']}]" if a["cancelada_por"] else ""
            if a.get("vinculo") == "texto":
                marca += " (cancelación deducida del texto: la anotación no cita el número; verificar)"
                motivos.append(f"Cancelación de la anotación {a['nro']} deducida del texto (sin número)")
            if ente_valorizacion(a) == ENTE_DESCONOCIDO:
                motivos.append(f"Anotación {a['nro']}: no se identificó si la valorización es departamental "
                               "(se tomó como departamental por precaución)")
            elif a.get("ente_evidencia"):
                notas.append(f"Anotación {a['nro']} de {r['matricula']}: departamental porque su resolución es la "
                             f"del proyecto {a['ente_evidencia']} de la Gobernación")
            f_anot = parsear_fecha(a["fecha"])
            f_apertura = parsear_fecha(registro.get("Fecha_Apertura_Folio"))
            if r["nivel"] and f_anot and f_apertura and f_anot > f_apertura:
                motivos.append(f"Anotación {a['nro']} inscrita en la mayor extensión {r['matricula']} el {a['fecha']}, "
                               f"después de abrirse este folio ({f_apertura:%d/%m/%Y}): verificar si el proyecto "
                               "cobijó este predio")
            if tipo_valorizacion(a) == "dudosa":
                motivos.append(f"Anotación {a['nro']}: código de valorización no reconocido ({_codigo(a['especificacion']) or 'sin código'})")
            textos.append(f"{r['matricula']} - {a['texto']}{marca}")
            detalle.append(f"{r['matricula']} anotación {a['nro']} del {a['fecha']}: {a['especificacion']}{marca}"
                           f" [{ente_valorizacion(a)}]")
        folio_canc = r["matricula_cancelacion"] or r["matricula"]
        for a in r["cancelaciones"]:
            textos.append(f"{folio_canc} - {a['texto']}")
            detalle.append(f"{folio_canc} anotación {a['nro']} del {a['fecha']}: {a['especificacion']}")
        if r["estado"] == "NO GRAVADA":
            notas.append("NO ESTÁ GRAVADA EN VUR")
        elif r["estado"] == ESTADO_INCOMPLETO:
            notas.append("No se halló valorización en lo revisado, pero faltaron matrices: puede estar valorizada")
            pendientes = r.get("pendientes") or []
            motivos.append("Revisión de matrices incompleta" + (
                f": revisar a mano {len(pendientes)} matrices ({', '.join(pendientes[:15])}"
                + (", …" if len(pendientes) > 15 else "") + ")" if pendientes else ""))
        if r["estado"] == "GRAVAMEN CANCELADO" and not r["valorizacion"]:
            motivos.append("Se halló la cancelación pero no el gravamen original")
        entes = {ente_valorizacion(a) for a in list(r["valorizacion"]) + list(r["cancelaciones"])}
        registro["Ente_Valorizacion"] = ", ".join(
            "NACIONAL (INVIAS)" if e == ENTE_NACIONAL else e
            for e in (ENTE_DEPARTAMENTAL, ENTE_NACIONAL, ENTE_DESCONOCIDO) if e in entes)
        otros = []
        for folio, a, ente in r.get("otros_entes", []):
            quien = "; ".join(limpiar_persona(p) for p in a["de"]) or "ente no indicado"
            marca = f" [cancelada por la anotación {a['cancelada_por']}]" if a.get("cancelada_por") else ""
            otros.append(f"{folio} anotación {a['nro']} del {a['fecha']}: {a['especificacion']} · {ente} "
                         f"({quien}){marca}")
        if otros:
            vigentes = [1 for _, a, _ in r["otros_entes"] if es_valorizacion(a) and not a.get("cancelada_por")]
            notas.append("Tiene valorización municipal " +
                         ("VIGENTE" if vigentes else "cancelada") +
                         ": no corresponde a la Gobernación; se deja anotada (columna Valorizacion_Otros_Entes)")
        afect = []
        for folio, a in r["afectaciones"]:
            marca = f" [cancelada por la anotación {a['cancelada_por']}]" if a["cancelada_por"] else " [VIGENTE]"
            if a.get("vinculo") == "texto":
                marca += " (cancelación deducida del texto; verificar)"
            bloque = (f"{folio} anotación {a['nro']} del {a['fecha']}: {a['especificacion']} · {ente_valorizacion(a)}"
                      f"{marca}\n{a['texto']}")
            canc = a.get("cancelacion")
            if canc:
                bloque += (f"\n--- Cancelación: {folio} anotación {canc['nro']} del {canc['fecha']}: "
                           f"{canc['especificacion']}\n{canc['texto']}")
            afect.append(bloque)
        if afect:
            # Afectación vigente, o cuya cancelación se dedujo del texto -> revisión del profesional.
            # Afectación cancelada con número -> no exige revisión, pero queda a la vista.
            dudosas = [a for _, a in r["afectaciones"]
                       if (not a["cancelada_por"] or a.get("vinculo") == "texto")
                       and ente_valorizacion(a) != ENTE_MUNICIPAL]
            if dudosas:
                motivos.append("Tiene afectación por valorización VIGENTE (o su cancelación no es clara): no define "
                               "el paz y salvo, pero debe tenerse en cuenta")
            else:
                notas.append("Tuvo afectación por valorización ya cancelada (ver Afectaciones_Valorizacion); "
                             "no define el paz y salvo")
        if r["no_reconocidas"]:
            motivos.append("Anotaciones que no se pudieron leer: " + "; ".join(r["no_reconocidas"]))
        motivos = list(dict.fromkeys(motivos))

        registro.update(
            Clasificacion_Municipio=etiqueta,
            Estado=r["estado"],
            Matricula_Con_Anotacion=r["matricula"],
            Nivel_Matriz="" if r["nivel"] is None else r["nivel"],
            Detalle_Valorizacion=recortar(" | ".join(detalle)),
            Propietario_Gravado="; ".join(dict.fromkeys(gravados)),
            Matricula_Cancelacion=r["matricula_cancelacion"],
            Observaciones=recortar("\n\n".join(textos)),
            Afectaciones_Valorizacion=recortar("\n\n".join(afect)),
            Valorizacion_Otros_Entes=recortar("\n".join(otros)),
            Confiabilidad=CONFIABILIDAD_REVISAR if motivos else CONFIABILIDAD_ALTA,
            Motivos_Revision="; ".join(motivos),
            Cadena_Revisada=recortar(" -> ".join(r["cadena"])),
            Folios_Revisados=len(r["cadena"]),
            Notas_Proceso="; ".join(notas + r["notas"]),
        )
        self.log_hilo(f"{circulo}-{numero}: {r['estado']} | {municipio} | {len(r['cadena'])} folio(s) revisado(s)")
        return dict(registro)

    def _flujo_diagnostico(self, partes):
        """Guarda las respuestas JSON de VUR de una matrícula para revisión."""
        cliente, sesion_vur = self._obtener_cliente()
        try:
            if not sesion_vur and not self._iniciar_sesion(cliente):
                return
            etiqueta = f"{partes[0]}-{partes[1]}"
            carpeta = self.ruta_excel.parent if self.ruta_excel else CARPETA_CONSULTAS
            ruta = carpeta / f"diagnostico_{etiqueta}.json"
            datos = {"datosBasicos": cliente.datos_basicos(*partes),
                     "estadoJuridico": cliente.estado_juridico(*partes)}
            with open(ruta, "w", encoding="utf-8") as f:
                json.dump(datos, f, ensure_ascii=False, indent=2)
            self.log_hilo(f"Diagnóstico guardado en {ruta}")
            self.cola.put(("info", f"Diagnóstico guardado en:\n{ruta}"))
        except PerfilChromeOcupado as e:
            self.cola.put(("info", str(e)))
        except Exception as e:
            self.log_hilo(f"Error en diagnóstico: {type(e).__name__}: {mensaje_corto(e)}")
        finally:
            if not cliente.vivo():
                cliente.cerrar_navegador()
            self.cola.put(("fin", None))


# ---------------------------------------------------------------------------
# Pruebas automáticas de las reglas (python vur_valorizacion.py --probar)
# ---------------------------------------------------------------------------
# Ejecútelas después de CUALQUIER cambio. Si alguna falla, no use el programa.
# Cada caso reproduce el formato real de las anotaciones de VUR con nombres y
# documentos ficticios. Cuando aparezca un error nuevo, agregue aquí un caso
# que lo reproduzca antes de corregirlo.


def ejecutar_autopruebas():
    import sys
    import unittest
    from datetime import date  # noqa: F401 - usada por los casos
    v = sys.modules[__name__]  # este mismo archivo
    P = "PERSONAS QUE INTERVIENEN EN EL ACTO (X-Titular de derecho real de dominio,I-Titular de dominio incompleto)"


    def an(nro, fecha, espec, lineas, cancela=None):
        """Arma una anotación con el mismo formato HTML que entrega VUR."""
        c = f"<br>    Se cancela anotación No: {cancela}" if cancela else ""
        return (f"ANOTACION: Nro {nro} Fecha: {fecha} Radicación: 1<br>Doc: OFICIO 1 VALOR ACTO: ${c}<br/>"
                f"ESPECIFICACION: {espec}<br/>{P}<br/>" + "<br/>".join(lineas))


    COMPRA = an(1, "01-01-1980", "101 COMPRAVENTA (MODO DE ADQUISICION)", ["DE: VENDEDOR FICTICIO", "A: TITULAR FICTICIO   CC 1  X"])
    HIPOTECA = an(2, "12-04-1996", "210 HIPOTECA ABIERTA CUANTIA INDETERMINADA NATURALEZA Y N: ESC. 446\r\nNATURALEZA JURIDICA DEL ACTO: GRAVAMEN (GRAVAMEN)",
                  ["DE: TITULAR FICTICIO", "A: BANCO FICTICIO"])
    VAL_430 = an(5, "13-05-1999", "430 GRAVAMEN POR CONTRIBUCION DE VALORIZACION (GRAVAMEN)", ["DE: DEPARTAMENTO DE ANTIOQUIA", "A: TITULAR FICTICIO"])
    CAN_5 = an(6, "16-06-2009", "0842 CANCELACION PROVIDENCIA ADMINISTRATIVA (CANCELACION)", ["A: TITULAR FICTICIO"], cancela=5)
    VAL_BELLO = an(5, "28-12-1999", "430 VALORIZACION OBRA 808 RESOLUCION 314 DE 01-12-99 (GRAVAMEN)", ["DE: IMPES DE BELLO"])
    CAN_BELLO = an(6, "10-11-2006", "0842 CANCELACION PROVIDENCIA ADMINISTRATIVA DE VALORIZACION OBRA 808. (CANCELACION)", ["DE: MUNICIPIO DE BELLO"])
    # Mismo formato que Bello pero inscrito por el Departamento (para probar la búsqueda del propietario).
    VAL_DEP = VAL_BELLO.replace("IMPES DE BELLO", "DEPARTAMENTO DE ANTIOQUIA")
    CAN_DEP = CAN_BELLO.replace("MUNICIPIO DE BELLO", "DEPARTAMENTO DE ANTIOQUIA")
    AFECT = an(8, "08-08-2002", "380 AFECTACION DE INENAJENABILIDAD POR VALORIZACION (MEDIDA CAUTELAR)", ["DE: PLANEACION Y VALORIZACION", "A: TITULAR FICTICIO"])
    CAN_AFECT = an(11, "24-08-2026", "0842 CANCELACION PROVIDENCIA ADMINISTRATIVA DE AFECTACION DE INENAJENABILIDAD POR VALORIZACION (CANCELACION)",
                   ["DE: ALCALDIA"], cancela=8)


    class API:
        """Sustituye a VUR: devuelve respuestas fijas por matrícula."""
        def __init__(self, db, ej):
            self.db, self.ej = db, ej

        def datos_basicos(self, c, n):
            return self.db.get(f"{c}-{n}")

        def estado_juridico(self, c, n):
            return self.ej.get(f"{c}-{n}")


    def folio(anotaciones):
        return v.analizar_folio([v.parsear_anotacion(x) for x in anotaciones])


    def consultar(db, ej, circulo, numero):
        app = v.App.__new__(v.App)
        app.cola = queue.Queue()
        reg = {c: "" for c in v.COLUMNAS_SALIDA}
        return app._consultar(API(db, ej), circulo, numero, reg)


    def db_basico(mpio, apertura="20/04/1981", matrices=(), propietarios=True):
        return {"circulo": "008", "numeroMatricula": "1", "municipio": {"nombre": mpio}, "fechaAperturaFolio": apertura,
                "matriculasMatriz": list(matrices),
                "propietarios": [{"nombre": "TITULAR FICTICIO", "numeroDocumento": "1", "titular": "X"}] if propietarios else []}


    class Clasificacion(unittest.TestCase):
        def test_hipoteca_no_es_valorizacion(self):
            self.assertEqual(folio([COMPRA, HIPOTECA])["estado"], "NO GRAVADA")

        def test_gravamen_vigente(self):
            self.assertEqual(folio([COMPRA, VAL_430])["estado"], "GRAVADA")

        def test_cancelacion_con_numero(self):
            r = folio([COMPRA, VAL_430, CAN_5])
            self.assertEqual(r["estado"], "GRAVAMEN CANCELADO")
            self.assertEqual(r["valorizacion"][0]["vinculo"], "numero")

        def test_cancelacion_sin_numero_bello(self):
            """Error del 23/10/2026: la cancelación sin número se tomaba como otro gravamen."""
            r = folio([COMPRA, VAL_BELLO, CAN_BELLO])
            self.assertEqual(r["estado"], "GRAVAMEN CANCELADO")
            self.assertEqual(r["valorizacion"][0]["vinculo"], "texto")

        def test_afectacion_no_define_estado(self):
            r = folio([COMPRA, AFECT, CAN_AFECT])
            self.assertEqual(r["estado"], "NO GRAVADA")
            self.assertEqual(len(r["afectaciones"]), 1)
            self.assertEqual(r["afectaciones"][0]["cancelada_por"], 11)

        def test_cancelacion_codigo_0723(self):
            """Caso real 024-12609 (23/10/2026): cancelación con código 0723, no 0842."""
            val = an(2, "23-07-2001", "0212 VALORIZACION (GRAVAMEN)", ["DE: MUNICIPIO"])
            can = an(3, "29-05-2003", "0723 CANCELACION VALORIZACION (CANCELACION)", ["DE: MUNICIPIO"], cancela=2)
            self.assertEqual(folio([COMPRA, val, can])["estado"], "GRAVAMEN CANCELADO")
            can_sin_marca = an(3, "29-05-2003", "0723 CANCELACION VALORIZACION", ["DE: MUNICIPIO"])
            self.assertEqual(folio([COMPRA, val, can_sin_marca])["estado"], "GRAVAMEN CANCELADO")

        def test_codigo_desconocido_es_dudosa(self):
            a = v.parsear_anotacion(an(7, "01-01-2010", "0999 OTRA ANOTACION DE VALORIZACION (OTRO)", ["DE: MUNICIPIO"]))
            self.assertEqual(v.tipo_valorizacion(a), "dudosa")


    class Resultados(unittest.TestCase):
        def test_confiabilidad_alta(self):
            r = consultar({"008-1": db_basico("NECHI")}, {"008-1": {"textoAnotaciones": [COMPRA, VAL_430, CAN_5]}}, "008", "1")
            self.assertEqual((r["Estado"], r["Confiabilidad"]), ("GRAVAMEN CANCELADO", "ALTA"))

        def test_afectacion_vigente_queda_para_revision(self):
            r = consultar({"008-1": db_basico("APARTADO")}, {"008-1": {"textoAnotaciones": [COMPRA, AFECT]}}, "008", "1")
            self.assertEqual((r["Estado"], r["Confiabilidad"]), ("NO GRAVADA", "REVISAR"))
            self.assertIn("afectación por valorización VIGENTE", r["Motivos_Revision"])
            self.assertIn("380 AFECTACION", r["Afectaciones_Valorizacion"])

        def test_bello_en_matriz_con_propietario_deducido(self):
            hijo = db_basico("BELLO", "19/12/2024", ["008-2"], propietarios=False)
            madre = db_basico("BELLO", "01/01/1990")
            r = consultar({"008-1": hijo, "008-2": madre},
                          {"008-1": {"textoAnotaciones": [an(2, "20-12-2024", "0125 COMPRAVENTA (MODO DE ADQUISICION)", ["A: COMPRADOR FICTICIO  CC 2  X"])]},
                           "008-2": {"textoAnotaciones": [COMPRA, VAL_DEP, CAN_DEP]}}, "008", "1")
            self.assertEqual(r["Estado"], "GRAVAMEN CANCELADO")
            self.assertEqual(r["Matricula_Con_Anotacion"], "008-2")
            self.assertEqual(r["Confiabilidad"], "REVISAR")
            self.assertIn("anotación 1", r["Propietario_Gravado"])
            self.assertIn("anotación 2", r["Propietarios_Actuales"])

        def test_municipio_000_no_consulta(self):
            r = consultar({"008-1": db_basico("GUARNE")}, {}, "008", "1")
            self.assertEqual((r["Estado"], r["Confiabilidad"]), ("NO GRAVADA", "ALTA"))

        def test_reintento_si_vur_responde_vacio(self):
            """Caso real 024-0024613: el 22/10 VUR respondió vacío y el 23/10 con datos."""
            import time
            class APIFalla(API):
                def __init__(self, *a):
                    super().__init__(*a)
                    self.llamadas = 0
                def datos_basicos(self, c, n):
                    self.llamadas += 1
                    return None if self.llamadas == 1 else super().datos_basicos(c, n)
            dormir, time.sleep = time.sleep, lambda s: None
            try:
                app = v.App.__new__(v.App)
                app.cola = queue.Queue()
                reg = {c: "" for c in v.COLUMNAS_SALIDA}
                api = APIFalla({"008-1": db_basico("NECHI")}, {"008-1": {"textoAnotaciones": [COMPRA, VAL_430]}})
                r = app._consultar(api, "008", "1", reg)
            finally:
                time.sleep = dormir
            self.assertEqual(r["Estado"], "GRAVADA")

        def test_sin_datos(self):
            import time
            dormir, time.sleep = time.sleep, lambda s: None
            try:
                r = consultar({}, {}, "008", "1")
            finally:
                time.sleep = dormir
            self.assertEqual((r["Estado"], r["Confiabilidad"]), ("SIN DATOS EN VUR", "REVISAR"))


    class SegundaPasada(unittest.TestCase):
        def test_seleccion(self):
            f = v.necesita_segunda_pasada
            self.assertTrue(f({"Estado": "SIN DATOS EN VUR"}))
            self.assertTrue(f({"Estado": "ERROR", "Notas_Proceso": "Falló tras 3 intentos"}))
            self.assertFalse(f({"Estado": "ERROR", "Notas_Proceso": "Formato de matrícula inválido"}))
            self.assertTrue(f({"Estado": v.ESTADO_INCOMPLETO,
                               "Notas_Proceso": "Matriz 017-7991: VUR no devolvió datos (dos intentos); no se pudo revisar"}))
            self.assertFalse(f({"Estado": v.ESTADO_INCOMPLETO, "Notas_Proceso": "Tope de seguridad de 300 folios alcanzado"}))
            self.assertFalse(f({"Estado": "NO GRAVADA", "Confiabilidad": "REVISAR",
                                "Motivos_Revision": "Tiene afectación por valorización"}))
            self.assertFalse(f({"Estado": "GRAVADA"}))

        def test_reconsulta_y_reemplaza(self):
            """Caso 024-0024613: primera pasada sin datos, segunda con valorización."""
            import threading
            import time
            import pandas as pd

            class APIRecupera(API):
                def __init__(self, *a):
                    super().__init__(*a)
                    self.activa = False
                def datos_basicos(self, c, n):
                    return super().datos_basicos(c, n) if self.activa else None

            api = APIRecupera({"008-1": db_basico("NECHI")}, {"008-1": {"textoAnotaciones": [COMPRA, VAL_430]}})
            app = v.App.__new__(v.App)
            app.cola, app.lock, app.detener, app.ruta_excel = queue.Queue(), threading.Lock(), threading.Event(), None
            app.df = pd.DataFrame([{"Matricula_Original": "MI 008-0000001", "Matricula_Limpia": "008-0000001"}])
            import tempfile
            temporal = tempfile.TemporaryDirectory()
            self.addCleanup(temporal.cleanup)
            app.historico, app._previo, app.usuario, app.equipo = v.Historico(temporal.name), {}, "prueba", "PC"
            dormir, espera, time.sleep = time.sleep, v.ESPERA_SEGUNDA_PASADA, lambda s: None
            v.ESPERA_SEGUNDA_PASADA = 0
            try:
                app.resultados = [app._procesar_matricula(api, app.df.iloc[0])]
                self.assertEqual(app.resultados[0]["Estado"], "SIN DATOS EN VUR")
                api.activa = True                      # VUR se recupera
                app._segunda_pasada(api)
            finally:
                time.sleep, v.ESPERA_SEGUNDA_PASADA = dormir, espera
            self.assertEqual(app.resultados[0]["Estado"], "GRAVADA")
            self.assertIn("cambió de SIN DATOS EN VUR a GRAVADA", app.resultados[0]["Segunda_Pasada"])


    class Matrices(unittest.TestCase):
        def test_ocho_niveles(self):
            db, ej = {}, {}
            for i in range(9):
                db[f"020-{100 + i}"] = {"fechaAperturaFolio": f"01/01/{2020 - i * 5}",
                                        "matriculasMatriz": [f"020-{101 + i}"] if i < 8 else []}
            ej["020-107"] = {"textoAnotaciones": [COMPRA, VAL_430]}
            r = v.revisar_cadena(API(db, ej), "020", "100", db["020-100"], date(1985, 6, 16))
            self.assertEqual((r["estado"], r["matricula"], r["nivel"]), ("GRAVADA", "020-107", 7))

        def test_corte_por_fecha(self):
            db = {"025-1": {"fechaAperturaFolio": "01/01/1970", "matriculasMatriz": ["025-9"]}}
            r = v.revisar_cadena(API(db, {}), "025", "1", db["025-1"], date(1973, 3, 8))
            self.assertEqual(len(r["cadena"]), 1)

        def test_matriz_sin_respuesta_es_incompleta(self):
            db = {"017-1": {"fechaAperturaFolio": "19/12/2023", "matriculasMatriz": ["017-2"]}}
            r = v.revisar_cadena(API(db, {}), "017", "1", db["017-1"], date(1988, 10, 19))
            self.assertEqual(r["estado"], v.ESTADO_INCOMPLETO)


    class Mejoras261026(unittest.TestCase):
        """Cambios del 26/10/2026 tras comparar el lote 'matriculas 2 monica' (23/10 vs 26/10)."""

        def test_anotacion_sin_especificacion_usa_naturaleza(self):
            antigua = ("ANOTACION: Nro 4 Fecha: 01-01-1985 Radicación: 1<br>Doc: RESOLUCION 1<br/>"
                       "NATURALEZA JURIDICA DEL ACTO: 430 GRAVAMEN POR CONTRIBUCION DE VALORIZACION<br/>DE: MUNICIPIO")
            self.assertEqual(folio([COMPRA, antigua])["estado"], "GRAVADA")

        def test_no_reconocida_dice_cual_y_si_menciona_valorizacion(self):
            rota = "Anotación ilegible de VALORIZACION sin número<br/>DE: MUNICIPIO"
            r = consultar({"017-1": db_basico("LA CEJA")}, {"017-1": {"textoAnotaciones": [COMPRA, rota, "  "]}},
                          "017", "1")
            self.assertEqual(r["Confiabilidad"], "REVISAR")
            self.assertIn("entrada 2 sin número de anotación y MENCIONA VALORIZACIÓN", r["Motivos_Revision"])
            self.assertNotIn("entrada 3", r["Motivos_Revision"])  # la entrada vacía se ignora
            self.assertIn("Anotación ilegible", r["Notas_Proceso"])

        def test_afectacion_cancelada_trae_texto_de_la_cancelacion(self):
            r = consultar({"008-1": db_basico("APARTADO")}, {"008-1": {"textoAnotaciones": [COMPRA, AFECT, CAN_AFECT]}},
                          "008", "1")
            self.assertIn("--- Cancelación: 008-1 anotación 11", r["Afectaciones_Valorizacion"])
            # Decisión del usuario (26/10/2026): afectación cancelada con número -> ALTA, pero visible.
            self.assertEqual((r["Estado"], r["Confiabilidad"]), ("NO GRAVADA", "ALTA"))
            self.assertIn("afectación por valorización ya cancelada", r["Notas_Proceso"])

        def test_propietario_gravado_desde_la_matriz(self):
            """Caso Bello 01N-5052127: el gravamen no nombra dueño y el folio no tiene compra anterior."""
            hijo = db_basico("BELLO", "19/12/2024", ["008-2"])
            con_gravamen = db_basico("BELLO", "24/06/1992", ["008-3"])
            abuela = db_basico("BELLO", "01/01/1970")
            venta_posterior = an(9, "01-01-1995", "0125 COMPRAVENTA (MODO DE ADQUISICION)", ["A: OTRO DUEÑO FICTICIO"])
            r = consultar({"008-1": hijo, "008-2": con_gravamen, "008-3": abuela},
                          {"008-1": {"textoAnotaciones": []},
                           "008-2": {"textoAnotaciones": [VAL_DEP, CAN_DEP]},
                           "008-3": {"textoAnotaciones": [COMPRA, venta_posterior]}}, "008", "1")
            self.assertEqual(r["Matricula_Con_Anotacion"], "008-2")
            self.assertIn("TITULAR FICTICIO", r["Propietario_Gravado"])
            self.assertIn("(dueño de la matriz 008-3 según su anotación 1, deducido)", r["Propietario_Gravado"])
            self.assertNotIn("OTRO DUEÑO", r["Propietario_Gravado"])  # venta posterior a la apertura del folio
            self.assertEqual(r["Confiabilidad"], "REVISAR")
            self.assertIn("deducido de la matriz", r["Motivos_Revision"])

        def test_excel_con_hoja_resumen(self):
            import tempfile
            import openpyxl
            regs = [dict(Matricula_Limpia="008-1", Estado="NO GRAVADA", Confiabilidad="ALTA"),
                    dict(Matricula_Limpia="008-2", Estado="GRAVADA", Confiabilidad="REVISAR", Motivos_Revision="=prueba")]
            with tempfile.TemporaryDirectory() as d:
                ruta = Path(d) / "r.xlsx"
                v.exportar_excel(regs, ruta)
                wb = openpyxl.load_workbook(ruta)
                self.assertEqual(wb.sheetnames, ["Resultados", "Resumen", "Para revisión"])
                self.assertEqual(wb.active.title, "Resumen")
                valores = [c for fila in wb["Resumen"].iter_rows(values_only=True) for c in fila if c is not None]
                self.assertIn("Requieren revisión del profesional", valores)
                self.assertIn("=prueba", valores)  # texto, no fórmula


    class RevisionFuncionario031126(unittest.TestCase):
        """Ajustes tras la revisión del funcionario de la lista del 29/10/2026."""

        def test_anotacion_sin_validez_se_lee_y_no_cuenta(self):
            invalida = an(4, "14-06-1983", "210 HIPOTECA (GRAVAMEN)", ["DE: TITULAR FICTICIO", "A: BANCO FICTICIO"]) \
                .replace("ANOTACION: Nro", "ANOTACION: *** ESTA ANOTACION NO TIENE VALIDEZ *** Nro")
            a = v.parsear_anotacion(invalida)
            self.assertEqual((a["nro"], a["sin_validez"]), (4, True))
            motivos, notas = v.describir_no_reconocidas("018-1", [v.parsear_anotacion(COMPRA), a])
            self.assertEqual(motivos, [])
            self.assertIn("NO TIENE VALIDEZ", notas[0])

        def test_valorizacion_sin_validez_no_grava_pero_se_revisa(self):
            invalida = VAL_430.replace("ANOTACION: Nro", "ANOTACION: *** ESTA ANOTACION NO TIENE VALIDEZ *** Nro")
            self.assertEqual(folio([COMPRA, invalida])["estado"], "NO GRAVADA")
            motivos, _ = v.describir_no_reconocidas("008-1", [v.parsear_anotacion(invalida)])
            self.assertIn("MENCIONA VALORIZACIÓN", motivos[0])

        def test_cancelacion_sin_validez_no_cancela(self):
            invalida = CAN_5.replace("ANOTACION: Nro", "ANOTACION: *** ESTA ANOTACION NO TIENE VALIDEZ *** Nro")
            self.assertEqual(folio([COMPRA, VAL_430, invalida])["estado"], "GRAVADA")

        def test_codigo_999_gravamen_es_valorizacion_normal(self):
            val = an(8, "12-06-1991", "999 GRAVAMEN DE VALORIZACION (430) (OTRO)",
                     ["DE: DEPARTAMENTO DE ANTIOQUIA DEPARTAMENTO ADMINISTRATIVO DE VALORIZACION"])
            self.assertEqual(v.tipo_valorizacion(v.parsear_anotacion(val)), "gravamen")
            otra = an(8, "12-06-1991", "999 VALORIZACION OBRA (OTRO)", ["DE: DEPARTAMENTO DE ANTIOQUIA"])
            self.assertEqual(v.tipo_valorizacion(v.parsear_anotacion(otra)), "dudosa")   # sin "GRAVAMEN": se revisa

        def test_propietario_de_la_adquisicion_anterior_no_pide_revision(self):
            sin_a = an(5, "13-05-1999", "430 GRAVAMEN POR CONTRIBUCION DE VALORIZACION (GRAVAMEN)",
                       ["DE: DEPARTAMENTO DE ANTIOQUIA"])
            r = consultar({"008-1": db_basico("NECHI")}, {"008-1": {"textoAnotaciones": [COMPRA, sin_a]}}, "008", "1")
            self.assertEqual((r["Estado"], r["Confiabilidad"]), ("GRAVADA", "ALTA"))
            self.assertIn("(propietario según anotación 1)", r["Propietario_Gravado"])
            self.assertIn("se tomó el de la adquisición anterior (anotación 1)", r["Notas_Proceso"])

        def test_propietarios_del_estado_juridico_no_piden_revision(self):
            r = consultar({"008-1": db_basico("NECHI", propietarios=False)},
                          {"008-1": {"textoAnotaciones": [COMPRA]}}, "008", "1")
            self.assertEqual((r["Estado"], r["Confiabilidad"]), ("NO GRAVADA", "ALTA"))
            self.assertIn("Propietarios actuales tomados del estado jurídico", r["Notas_Proceso"])

        def test_sugerencia_de_matricula_con_circulo_al_final(self):
            self.assertEqual(v.sugerir_matricula("1554984001"), "001-1554984")
            self.assertEqual(v.sugerir_matricula("0093586020"), "020-0093586")
            self.assertEqual(v.sugerir_matricula("1554984-01N"), "01N-1554984")
            self.assertEqual(v.sugerir_matricula("035-457"), "")
            self.assertEqual(v.sugerir_matricula("12345"), "")

        def test_hoja_para_revision_con_veredicto(self):
            import tempfile
            import openpyxl
            regs = [dict(Matricula_Limpia="020-1", Estado="GRAVAMEN CANCELADO", Confiabilidad="REVISAR",
                         Motivos_Revision="x", Matricula_Con_Anotacion="020-9", Nivel_Matriz="2"),
                    dict(Matricula_Limpia="020-2", Estado="NO GRAVADA", Confiabilidad="ALTA")]
            with tempfile.TemporaryDirectory() as d:
                ruta = Path(d) / "r.xlsx"
                v.exportar_excel(regs, ruta)
                ws = openpyxl.load_workbook(ruta)["Para revisión"]
                encabezado = [c.value for c in ws[1]]
                self.assertEqual(ws.max_row, 2)                       # solo las que requieren revisión
                fila = dict(zip(encabezado, [c.value for c in ws[2]]))
                self.assertEqual((fila["Matrícula"], fila["Folio con la anotación"], fila["Nivel de matriz"]),
                                 ("020-1", "020-9", "2"))
                self.assertIn("VALORIZADA Y CANCELADA", fila["Resultado"])
                validacion = ws.data_validations.dataValidation[0]
                self.assertIn("Correcto,Incorrecto,Duda", validacion.formula1)

    class SinConsola(unittest.TestCase):
        def test_busca_pythonw_junto_a_python(self):
            import tempfile
            with tempfile.TemporaryDirectory() as d:
                (Path(d) / "python.exe").write_text("")
                self.assertIsNone(v.python_sin_consola(Path(d) / "python.exe"))      # sin pythonw: no se cambia
                (Path(d) / "pythonw.exe").write_text("")
                self.assertEqual(v.python_sin_consola(Path(d) / "python.exe"), Path(d) / "pythonw.exe")
                self.assertIsNone(v.python_sin_consola(Path(d) / "pythonw.exe"))     # ya es pythonw

    class Fallo121126(unittest.TestCase):
        """025-0041332 (Carolina): el gravamen "430 AFECTACION POR VALORIZACION MEDIDA CAUTELAR
        (GRAVAMEN)" de la matriz 025-5759 se informaba como afectación y la matrícula salía
        NO GRAVADA; además su ente ("DEPARTAMENTO ADMINISTRATIVO DE VALORIZACION", res. 1114 de
        1997 = proyecto 005) quedaba SIN IDENTIFICAR. Textos reales del histórico del 10/11/2026."""
        GRAV_6 = ("ANOTACION: Nro 6 Fecha: 26-09-1997 Radicación: 1625<br>Doc: RESOLUCION 1114 DEL 1997-08-11 00:00:00 "
                  "VALORIZACION DE MEDELLIN VALOR ACTO: $<br/>ESPECIFICACION: 430 AFECTACION POR VALORIZACION MEDIDA "
                  f"CAUTELAR (GRAVAMEN)<br/>{P}<br/>DE: DEPARTAMENTO ADMINISTRATIVO DE VALORIZACION<br/>A: TITULAR FICTICIO X")
        CANC_8 = ("ANOTACION: Nro 8 Fecha: 25-11-1998 Radicación: 2013<br>Doc: OFICIO 890 DEL 1998-11-10 00:00:00 "
                  "VALORIZACION DE MEDELLIN VALOR ACTO: $<br>Se cancela anotación No: 6<br/>ESPECIFICACION: 780 "
                  f"CANCELACION DE VALORIZACION (CANCELACION)<br/>{P}<br/>DE: DEPARTAMENTO ADMINISTRATIVO DE VALORIZACION")

        def test_430_con_naturaleza_gravamen_es_gravamen_aunque_diga_afectacion(self):
            self.assertEqual(v.tipo_valorizacion(v.parsear_anotacion(self.GRAV_6)), "gravamen")
            self.assertEqual(v.tipo_valorizacion(v.parsear_anotacion(AFECT)), "afectacion")   # 380 sigue informativa
            self.assertEqual(folio([COMPRA, self.GRAV_6])["estado"], "GRAVADA")
            self.assertEqual(folio([COMPRA, self.GRAV_6, self.CANC_8])["estado"], "GRAVAMEN CANCELADO")

        def test_departamento_administrativo_de_valorizacion_es_la_gobernacion(self):
            self.assertEqual(v.ente_valorizacion(v.parsear_anotacion(self.GRAV_6)), "DEPARTAMENTAL")
            municipal = v.parsear_anotacion(an(1, "01-01-2000", "430 VALORIZACION (GRAVAMEN)",
                                              ["DE: DEPARTAMENTO ADMINISTRATIVO DE VALORIZACION MUNICIPAL"]))
            self.assertEqual(v.ente_valorizacion(municipal), "MUNICIPAL")

        def test_resolucion_del_proyecto_identifica_el_ente(self):
            a = v.parsear_anotacion(self.GRAV_6.replace("DE: DEPARTAMENTO ADMINISTRATIVO DE VALORIZACION<br/>", ""))
            self.assertEqual(v.ente_valorizacion(a), "SIN IDENTIFICAR")   # sin municipio no hay con qué comparar
            a["municipio_consulta"] = "CAROLINA"
            self.assertEqual(v.ente_valorizacion(a), "DEPARTAMENTAL")
            self.assertIn("res. 1114 de 1997", a["ente_evidencia"])
            self.assertEqual(v.proyecto_por_resolucion("CAROLINA", "RESOLUCION 9999 DEL 1997-08-11"), "")
            self.assertEqual(v.proyecto_por_resolucion("CAROLINA", "RESOLUCION 1114 DEL 1990-08-11"), "")

        def test_matricula_025_0041332_sube_a_la_matriz_y_encuentra_el_gravamen(self):
            db = {"025-41332": dict(db_basico("CAROLINA", "01/10/2025", ["025-36505"]), circulo="025", numeroMatricula="41332"),
                  "025-36505": dict(db_basico("CAROLINA", "14/07/2020", ["025-18739"]), circulo="025", numeroMatricula="36505"),
                  "025-18739": dict(db_basico("CAROLINA", "16/06/1999", ["025-5759"]), circulo="025", numeroMatricula="18739"),
                  "025-5759": dict(db_basico("CAROLINA", "11/03/1985"), circulo="025", numeroMatricula="5759")}
            ej = {"025-41332": {"textoAnotaciones": [COMPRA]}, "025-36505": {"textoAnotaciones": [COMPRA]},
                  "025-18739": {"textoAnotaciones": [COMPRA]},
                  "025-5759": {"textoAnotaciones": [COMPRA, self.GRAV_6, self.CANC_8]}}
            r = consultar(db, ej, "025", "41332")
            self.assertEqual((r["Estado"], r["Matricula_Con_Anotacion"], r["Nivel_Matriz"]), ("GRAVAMEN CANCELADO", "025-5759", 3))
            self.assertEqual(r["Ente_Valorizacion"], "DEPARTAMENTAL")
            self.assertIn("VALORIZADA Y CANCELADA (DEPARTAMENTAL)", v.conclusion(r))
            self.assertIn("TITULAR FICTICIO", r["Propietarios_Actuales"])   # el propietario actual se informa aparte
            self.assertEqual(r["Afectaciones_Valorizacion"], "")
            # Si la cancelación no existiera, la matrícula saldría GRAVADA
            ej["025-5759"] = {"textoAnotaciones": [COMPRA, self.GRAV_6]}
            r = consultar(db, ej, "025", "41332")
            self.assertEqual((r["Estado"], v.conclusion(r)[:26]), ("GRAVADA", "VALORIZADA (DEPARTAMENTAL)"))

    class DatosPredio181126(unittest.TestCase):
        """Pedido del 18/11/2026: dirección, municipio, propietario actual y % para TODAS las matrículas."""

        def test_porcentajes(self):
            self.assertEqual(v.porcentaje_en_texto("OLGA ISAZA (CC 1) -EL 40%"), 40.0)
            self.assertEqual(v.porcentaje_en_texto("X 33,34 %"), 33.34)
            self.assertIsNone(v.porcentaje_en_texto("GALLEGO C.C. 32'327.124.%"))   # número de cédula, no %
            self.assertIsNone(v.porcentaje_en_texto("SIN PORCENTAJE"))
            self.assertEqual(v.participacion([("A", None)]), "A: 100% (único propietario)")
            self.assertIn("Presunto: partes iguales, 25% cada uno", v.participacion([(n, None) for n in "ABCD"]))
            t = v.participacion([("A", 40.0), ("B", 60.0)])
            self.assertEqual(t, "A: 40% (VUR); B: 60% (VUR)")
            t = v.participacion([("A", 50.0), ("B", None), ("C", None)])
            self.assertEqual(t, "A: 50% (VUR); B: 25% (deducido: resto hasta 100%); C: 25% (deducido: resto hasta 100%)")
            self.assertIn("suman 66.67%: VUR no lista a todos", v.participacion([("A", 33.34), ("B", 33.33)]))
            self.assertIn("el otro 80% no aparece", v.participacion([("A", 20.0)]))
            self.assertEqual(v._nombre_corto("MARIA RESTREPO C.C. 32'327.124.% X"), "MARIA RESTREPO")
            self.assertEqual(v._nombre_corto("INVERSORA JF S.A.S. ( ) X"), "INVERSORA JF S.A.S.")

        def _db(self, **extra):
            base = dict(db_basico("LA UNION"), circulo="017", numeroMatricula="1", estadoFolio="ACTIVO")
            base.update(extra)
            return base

        def test_municipio_no_gravado_igual_trae_propietarios_y_direccion(self):
            # 000 (no se analiza valorización) y sin propietarios ni dirección en datos básicos
            db = {"017-1": self._db(propietarios=[], direccion="", matriculasMatriz=["017-9"]),
                  "017-9": self._db(direccion="LOTE LA ESPERANZA VEREDA X")}
            ej = {"017-1": {"textoAnotaciones": [COMPRA]}}
            r = consultar(db, ej, "017", "1")
            self.assertEqual(r["Estado"], "NO GRAVADA")
            self.assertIn("TITULAR FICTICIO", r["Propietarios_Actuales"])
            self.assertEqual(r["Participacion_Propietarios"], "TITULAR FICTICIO: 100% (único propietario)")
            self.assertEqual(r["Direccion_Inmueble"], "SIN DIRECCIÓN EN VUR · la matriz 017-9 registra: LOTE LA ESPERANZA VEREDA X")
            self.assertIn("se muestra la de la matriz 017-9", r["Notas_Proceso"])

        def test_porcentaje_de_vur_en_datos_basicos(self):
            props = [{"nombre": "OLGA ISAZA -EL 40%", "numeroDocumento": "1", "titular": "X"},
                     {"nombre": "JUAN ARANGO", "numeroDocumento": "2", "titular": "X", "porcentajeParticipacion": "60"}]
            r = consultar({"017-1": self._db(propietarios=props, direccion="CL 1 # 2-3")}, {}, "017", "1")
            self.assertEqual(r["Participacion_Propietarios"], "OLGA ISAZA: 40% (VUR); JUAN ARANGO: 60% (VUR)")
            self.assertEqual(r["Direccion_Inmueble"], "CL 1 # 2-3")

        def test_sin_matriz_ni_direccion(self):
            r = consultar({"017-1": self._db(direccion="")}, {}, "017", "1")
            self.assertEqual(r["Direccion_Inmueble"], "SIN DIRECCIÓN EN VUR")

    class MayorExtension181126(unittest.TestCase):
        """018-0043686 (Peñol): folio abierto el 14/04/1989, siete semanas antes de la resolución 49
        del 06/06/1989; la valorización está en la mayor extensión 018-0002225. Datos de anotación
        y aperturas de las matrices son de prueba (no se tienen los reales)."""

        def test_sube_a_la_mayor_extension_dentro_del_margen(self):
            val = an(9, "15-11-1989", "430 GRAVAMEN DE VALORIZACION (GRAVAMEN)", ["DE: DEPARTAMENTO DE ANTIOQUIA", "A: TITULAR FICTICIO X"])
            db = {"018-43686": dict(db_basico("PENOL", "14/04/1989", ["018-20000"]), circulo="018", numeroMatricula="43686"),
                  "018-20000": dict(db_basico("PENOL", "10/03/1983", ["018-2225"]), circulo="018", numeroMatricula="20000"),
                  "018-2225": dict(db_basico("PENOL", "02/01/1972"), circulo="018", numeroMatricula="2225")}
            ej = {"018-43686": {"textoAnotaciones": [COMPRA]}, "018-20000": {"textoAnotaciones": [COMPRA]},
                  "018-2225": {"textoAnotaciones": [COMPRA, val]}}
            r = consultar(db, ej, "018", "43686")
            self.assertEqual((r["Estado"], r["Matricula_Con_Anotacion"], r["Nivel_Matriz"]), ("GRAVADA", "018-2225", 2))
            self.assertIn("después de abrirse este folio (14/04/1989)", r["Motivos_Revision"])
            self.assertIn("dentro del margen", r["Notas_Proceso"])

        def test_folio_muy_anterior_a_la_fecha_limite_no_sube(self):
            db = {"018-1": dict(db_basico("PENOL", "02/01/1975", ["018-9"]), circulo="018", numeroMatricula="1")}
            r = consultar(db, {"018-1": {"textoAnotaciones": [COMPRA]}}, "018", "1")
            self.assertEqual((r["Estado"], r["Folios_Revisados"]), ("NO GRAVADA", 1))
            self.assertIn("más de 10 años antes", r["Notas_Proceso"])

    class Englobe201126(unittest.TestCase):
        """020-0237753 (Rionegro): el englobe 020-225598 tiene 41 matrices; con el tope de 40 no se
        revisaban y el estado "NO GRAVADA - REVISION INCOMPLETA" se leía como no gravada. La
        valorización estaba en la matriz 020-0027629 (folio CERRADO). Anotaciones de prueba."""
        VAL = an(5, "20-10-1988", "430 GRAVAMEN DE VALORIZACION (GRAVAMEN)", ["DE: DEPARTAMENTO DE ANTIOQUIA", "A: TITULAR FICTICIO X"])

        def _cadena(self, n_matrices):
            matrices = ["020-27629"] + [f"020-9{k:04d}" for k in range(1, n_matrices)]
            db = {"020-237753": dict(db_basico("RIONEGRO", "09/10/2023", ["020-225598"]), circulo="020", numeroMatricula="237753"),
                  "020-225598": dict(db_basico("RIONEGRO", "17/08/2022", matrices), circulo="020", numeroMatricula="225598"),
                  "020-27629": dict(db_basico("RIONEGRO", "17/08/1988"), circulo="020", numeroMatricula="27629", estadoFolio="CERRADO")}
            for m in matrices[1:]:
                db[m] = dict(db_basico("RIONEGRO", "01/01/1980"), circulo="020", numeroMatricula=m[4:])
            ej = {k: {"textoAnotaciones": [COMPRA]} for k in db}
            ej["020-27629"] = {"textoAnotaciones": [COMPRA, self.VAL]}
            return db, ej

        def test_englobe_de_41_matrices_se_revisa(self):
            db, ej = self._cadena(41)
            r = consultar(db, ej, "020", "237753")
            self.assertEqual((r["Estado"], r["Matricula_Con_Anotacion"], r["Nivel_Matriz"]), ("GRAVADA", "020-27629", 2))

        def test_englobe_muy_grande_lista_las_matrices_pendientes(self):
            db, ej = self._cadena(v.MAX_MATRICES_POR_FOLIO + 1)
            r = consultar(db, ej, "020", "237753")
            self.assertEqual(r["Estado"], "REVISION INCOMPLETA")
            self.assertIn("SIN DETERMINAR", v.conclusion(r))
            self.assertIn("revisar a mano 101 matrices (020-27629", r["Motivos_Revision"])

        def test_folio_cerrado_consultado_muestra_su_valorizacion(self):
            db, ej = self._cadena(1)
            r = consultar(db, ej, "020", "27629")
            self.assertEqual(r["Estado"], v.ESTADO_FOLIO_NO_ACTIVO)
            self.assertEqual(r["Matricula_Con_Anotacion"], "020-27629")
            self.assertIn("430 GRAVAMEN DE VALORIZACION", r["Detalle_Valorizacion"])
            self.assertIn("SUS ANOTACIONES REGISTRAN VALORIZACIÓN DEPARTAMENTAL (ver detalle)", v.conclusion(r))

    class Traslados011226(unittest.TestCase):
        """018-0013188 (Carmen de Viboral) aparece en VUR con folio TRASLADADO; listas de traslados del área."""

        def test_listas_cargadas(self):
            self.assertEqual(v.destino_traslado("035", "2472")[1], "024-0016653")      # Anzá
            self.assertEqual(v.destino_traslado("004", "9")[1], "005-0020325")         # Concordia
            self.assertEqual(v.origen_traslado("005", "20325")[0], "004-0000009")
            self.assertIn("matrícula actual probable 015-0012345", v.destino_traslado("037", "12345")[0])
            self.assertIn("buscarla en VUR", v.destino_traslado("018", "13188")[0])
            self.assertEqual(v.destino_traslado("018", "13188")[1], "")

        def test_folio_trasladado_se_marca_traslado_y_analiza_la_actual(self):
            val = an(3, "01-02-1990", "430 GRAVAMEN DE VALORIZACION (GRAVAMEN)", ["DE: DEPARTAMENTO DE ANTIOQUIA"])
            db = {"035-2472": dict(db_basico("ANZA"), circulo="035", numeroMatricula="2472", estadoFolio="TRASLADADO"),
                  "024-16653": dict(db_basico("ANZA"), circulo="024", numeroMatricula="16653")}
            ej = {"035-2472": {"textoAnotaciones": [COMPRA]}, "024-16653": {"textoAnotaciones": [COMPRA, val]}}
            r = consultar(db, ej, "035", "2472")
            self.assertEqual((r["Estado"], r["Confiabilidad"]), ("TRASLADO", "REVISAR"))
            self.assertIn("matrícula actual 024-0016653", r["Traslado_Circulo"])
            self.assertIn("024-0016653: VALORIZADA", r["Resultado_Matricula_Actual"])
            t = v.conclusion(r)
            self.assertTrue(t.startswith("TRASLADO DE CÍRCULO REGISTRAL: REVISAR A FONDO · matrícula actual 024-0016653"))

        def test_folio_trasladado_sin_lista(self):
            db = {"018-13188": dict(db_basico("CARMEN DE VIBORAL"), circulo="018", numeroMatricula="13188",
                                    estadoFolio="TRASLADADO")}
            r = consultar(db, {"018-13188": {"textoAnotaciones": [COMPRA]}}, "018", "13188")
            self.assertEqual(r["Estado"], "TRASLADO")
            self.assertIn("buscarla en VUR", v.conclusion(r))

        def test_folio_que_vino_por_traslado_revisa_el_anterior(self):
            val = an(3, "01-02-1990", "430 GRAVAMEN DE VALORIZACION (GRAVAMEN)", ["DE: DEPARTAMENTO DE ANTIOQUIA"])
            db = {"024-16653": dict(db_basico("ANZA", "15/06/2007"), circulo="024", numeroMatricula="16653"),
                  "035-2472": dict(db_basico("ANZA", "01/01/1980"), circulo="035", numeroMatricula="2472",
                                   estadoFolio="TRASLADADO")}
            ej = {"024-16653": {"textoAnotaciones": [COMPRA]}, "035-2472": {"textoAnotaciones": [COMPRA, val]}}
            r = consultar(db, ej, "024", "16653")
            self.assertEqual((r["Estado"], r["Matricula_Con_Anotacion"]), ("GRAVADA", "035-2472"))
            self.assertIn("proviene del traslado de la 035-0002472", r["Traslado_Circulo"])

    class TipoPredio(unittest.TestCase):
        def test_zona_desde_la_referencia_catastral(self):
            self.assertEqual(v.zona_catastral("054000001000000020428000000000"), "RURAL")   # 017-45587 (La Unión)
            self.assertEqual(v.zona_catastral("05001010100000010001"), "URBANO")
            self.assertIn("CORREGIMIENTO", v.zona_catastral("05001020100000010001"))
            self.assertEqual(v.zona_catastral("12345"), "")
            self.assertIn("RURAL (según la referencia catastral",
                          v.tipo_predio({"tipoPredio": "Sin información", "referenciaCatastral": "054000001000000020428000000000"}))
            self.assertEqual(v.tipo_predio({"tipoPredio": "URBANO", "referenciaCatastral": "054000001000000020428000000000"}), "URBANO")

    class Comparacion(unittest.TestCase):
        def _excel(self, d, nombre, regs):
            ruta = Path(d) / nombre
            v.exportar_excel(regs, ruta)
            return ruta

        def test_detecta_cambios_y_causa(self):
            import tempfile
            import openpyxl
            base = dict(Matricula_Limpia="01N-1", Municipio="BELLO", Confiabilidad="ALTA",
                        Cadena_Revisada="01N-1 (nivel 0, apertura ?, 5 anotaciones: GRAVADA)", Version_Aplicativo="A")
            with tempfile.TemporaryDirectory() as d:
                antes = self._excel(d, "a.xlsx", [dict(base, Estado="GRAVADA"), dict(base, Matricula_Limpia="01N-2", Estado="NO GRAVADA")])
                ahora = self._excel(d, "b.xlsx", [dict(base, Estado="GRAVAMEN CANCELADO",
                                                       Cadena_Revisada="01N-1 (nivel 0, apertura ?, 6 anotaciones: X)"),
                                                  dict(base, Matricula_Limpia="01N-2", Estado="NO GRAVADA"),
                                                  dict(base, Matricula_Limpia="01N-3", Estado="NO GRAVADA")])
                r = v.comparar_resultados(antes, ahora, Path(d) / "c.xlsx")
                self.assertEqual((r["comunes"], r["iguales"], r["cambio_estado"], r["solo_ahora"]), (2, 1, 1, 1))
                fila = list(openpyxl.load_workbook(Path(d) / "c.xlsx")["Cambios"].iter_rows(min_row=2, values_only=True))[0]
                self.assertEqual(fila[0], "01N-1")
                self.assertIn("inscripciones nuevas", fila[7])

        def test_lotes_distintos(self):
            import tempfile
            with tempfile.TemporaryDirectory() as d:
                a = self._excel(d, "a.xlsx", [dict(Matricula_Limpia="001-1", Estado="NO GRAVADA")])
                b = self._excel(d, "b.xlsx", [dict(Matricula_Limpia="002-1", Estado="NO GRAVADA")])
                with self.assertRaises(ValueError):
                    v.comparar_resultados(a, b, Path(d) / "c.xlsx")


    class HistoricoConsultas(unittest.TestCase):
        def setUp(self):
            import tempfile
            self.tmp = tempfile.TemporaryDirectory()
            self.addCleanup(self.tmp.cleanup)

        def reg(self, m="008-1", estado="NO GRAVADA", conf="ALTA", dias=1, **extra):
            from datetime import datetime, timedelta
            r = {"Matricula_Limpia": m, "Estado": estado, "Confiabilidad": conf,
                 "Fecha_Consulta": f"{datetime.now() - timedelta(days=dias):%Y-%m-%d %H:%M:%S}", "Funcionario": "jperez",
                 "Version_Reglas": v.VERSION_REGLAS}
            r.update(extra)
            return r

        def test_reglas_de_reutilizacion(self):
            e = v.evaluar_historico
            self.assertTrue(e(self.reg())[0])
            self.assertTrue(e(self.reg(estado="GRAVADA"))[0])
            self.assertFalse(e(self.reg(dias=v.VIGENCIA_HISTORICO_DIAS + 1))[0])       # vencida
            self.assertFalse(e(self.reg(conf="REVISAR"))[0])                           # requería revisión
            self.assertFalse(e(self.reg(estado="SIN DATOS EN VUR"))[0])
            self.assertFalse(e(self.reg(estado=v.ESTADO_INCOMPLETO))[0])
            self.assertFalse(e(self.reg(Version_Reglas="2026.01.01-1"))[0])            # reglas anteriores
            self.assertIn("jperez", e(self.reg())[1])

        def test_guardar_y_recargar_con_varios_usuarios(self):
            a = v.Historico(self.tmp.name)
            a.agregar(self.reg("008-1", dias=3))
            b = v.Historico(self.tmp.name)        # otra ventana / otro funcionario
            b._archivo_sesion = Path(self.tmp.name) / "registros" / "otro.jsonl"
            b.agregar(self.reg("008-1", estado="GRAVADA", dias=0))
            b.agregar(self.reg("008-2", estado="ERROR", conf="REVISAR", dias=0))
            (Path(self.tmp.name) / "registros" / "danado.jsonl").write_text('{"roto": \n', encoding="utf-8")
            h = v.Historico(self.tmp.name)
            self.assertEqual(h.cargar(), 2)
            self.assertEqual(h.buscar("008-1")["Estado"], "GRAVADA")            # el más reciente
            self.assertTrue(h.exportar_excel())
            self.assertTrue(h.archivo_excel.exists())

        def test_un_error_no_tapa_un_resultado_valido(self):
            h = v.Historico(self.tmp.name)
            h.agregar(self.reg("008-1", estado="NO GRAVADA", dias=2))
            h.agregar(self.reg("008-1", estado="ERROR", conf="REVISAR", dias=0))
            self.assertEqual(h.buscar("008-1")["Estado"], "NO GRAVADA")


    class CarpetaTrabajo(unittest.TestCase):
        def test_crea_subcarpetas_y_guarda_eleccion(self):
            import tempfile
            with tempfile.TemporaryDirectory() as d:
                config_original = v.ARCHIVO_CONFIG
                consultas, historico = v.CARPETA_CONSULTAS, v.CARPETA_HISTORICO
                try:
                    v.ARCHIVO_CONFIG = Path(d) / "appdata" / "VUR_Valorizacion" / "config.json"
                    destino = Path(d) / "Mi carpeta VUR"
                    v.aplicar_carpeta_trabajo(destino, guardar=True)
                    for sub in v.SUBCARPETAS_TRABAJO:
                        self.assertTrue((destino / sub).is_dir())
                    self.assertEqual(v.leer_carpeta_trabajo(), destino)
                    self.assertEqual(v.CARPETA_CONSULTAS, destino / "consultas")
                finally:
                    v.ARCHIVO_CONFIG, v.CARPETA_CONSULTAS, v.CARPETA_HISTORICO = config_original, consultas, historico


    class ExcelConcluyente(unittest.TestCase):
        """Pedido de los profesionales (27/10/2026): las primeras columnas deben ser concluyentes."""

        def test_conclusion(self):
            self.assertEqual(v.conclusion({"Estado": "NO GRAVADA", "Confiabilidad": "ALTA"}), "NO VALORIZADA (DEPARTAMENTAL NI INVIAS)")
            t = v.conclusion({"Estado": "GRAVAMEN CANCELADO", "Matricula_Con_Anotacion": "01N-5052127",
                              "Nivel_Matriz": 3, "Confiabilidad": "REVISAR"})
            self.assertEqual(t, "VALORIZADA Y CANCELADA (DEPARTAMENTAL) · anotación en la matriz 01N-5052127 (nivel 3)"
                                " · REQUIERE REVISIÓN MANUAL")
            self.assertIn("misma matrícula", v.conclusion({"Estado": "GRAVADA", "Matricula_Con_Anotacion": "008-1",
                                                            "Nivel_Matriz": 0}))

        def test_orden_y_columnas_agrupadas(self):
            import tempfile
            import openpyxl
            with tempfile.TemporaryDirectory() as d:
                ruta = Path(d) / "r.xlsx"
                v.exportar_excel([dict(Matricula_Original="MI 008-1", Matricula_Limpia="008-1", Estado="GRAVADA",
                                       Confiabilidad="ALTA")], ruta)
                wb = openpyxl.load_workbook(ruta)
                ws = wb["Resultados"]
                encabezado = [c.value for c in ws[1]]
                self.assertEqual(encabezado[:3], ["Matricula_Original", "Resultado", "Confiabilidad"])
                self.assertEqual(ws["B2"].value, "VALORIZADA (DEPARTAMENTAL)")
                self.assertEqual(set(encabezado) - {"Resultado"}, set(v.COLUMNAS_SALIDA))  # no se pierde ninguna
                oculta = openpyxl.utils.get_column_letter(len(v.COLUMNAS_VISIBLES) + 1)
                self.assertTrue(any(dim.hidden and dim.min <= openpyxl.utils.column_index_from_string(oculta) <= dim.max
                                    for dim in ws.column_dimensions.values()))
                wb.close()

    class Auditoria281026(unittest.TestCase):
        """Hallazgos de la auditoría del 28/10/2026 con los registros reales del histórico."""

        def test_englobe_no_gasta_cupo(self):
            matrices = [f"018-{n}" for n in range(1000, 1000 + v.MAX_MATRICES_POR_FOLIO + 5)]
            db = {"018-1": {"fechaAperturaFolio": "16/07/1993", "matriculasMatriz": ["018-2"]},
                  "018-2": {"fechaAperturaFolio": "24/12/1990", "matriculasMatriz": matrices}}
            api = API(db, {})
            llamadas = []
            original = api.datos_basicos
            api.datos_basicos = lambda c, n: llamadas.append(n) or original(c, n)
            r = v.revisar_cadena(api, "018", "1", db["018-1"], date(1989, 6, 6))
            self.assertEqual(r["estado"], v.ESTADO_INCOMPLETO)
            self.assertLessEqual(len(llamadas), 2)          # antes: una consulta por cada matriz
            self.assertTrue(any("englobe" in n for n in r["notas"]))

        def test_sin_datos_repetido_se_explica(self):
            import queue
            import tempfile
            import threading
            app = v.App.__new__(v.App)
            app.cola, app.lock, app.detener = queue.Queue(), threading.Lock(), threading.Event()
            tmp = tempfile.TemporaryDirectory()
            self.addCleanup(tmp.cleanup)
            app.historico, app.usuario, app.equipo = v.Historico(tmp.name), "prueba", "PC"
            app._previo = {"017-0930102": {"Estado": "SIN DATOS EN VUR", "Fecha_Consulta": "2026-10-27 15:09:25"}}
            import time
            dormir, time.sleep = time.sleep, lambda s: None
            try:
                r = app._consultar_y_registrar(API({}, {}), {"Matricula_Original": "MI 017-0930102",
                                                             "Matricula_Limpia": "017-0930102"})
            finally:
                time.sleep = dormir
            self.assertIn("Tampoco tuvo datos en la consulta del 27/10/2026", r["Motivos_Revision"])

    class ConsultasParalelas(unittest.TestCase):
        """Datos básicos de las matrices de un folio pedidos de a 3, con vuelta a una por una si algo falla."""

        def cliente(self, falla=False):
            import json as _json
            datos = {f"datosBasicos/tierras/020-{n}": {"fechaAperturaFolio": "01/01/1970", "matriculasMatriz": []}
                     for n in range(2, 7)}
            datos["datosBasicos/tierras/020-1"] = {"fechaAperturaFolio": "01/01/2020",
                                                   "matriculasMatriz": [f"020-{n}" for n in range(2, 7)]}
            for n in range(1, 7):
                datos[f"estadoJuridico/tierras/020-{n}"] = {"textoAnotaciones": [COMPRA]}

            def respuesta(url, en_lote=False):
                ruta = url.split("consultaIndices/")[1]
                if falla and en_lote and ruta.endswith("020-4"):  # falla solo dentro del lote
                    return {"error": "red caída"}
                return {"status": 200, "url": url, "tipo": "application/json", "texto": _json.dumps(datos.get(ruta, {}))}

            class Navegador:
                current_url = "https://www.vur.gov.co/portal/pages/vur/inicio.jsf"
                lotes, sueltas = [], []

                def execute_async_script(self, js, *args):
                    if js is v.JS_FETCH_VARIOS:
                        self.lotes.append(len(args[0]))
                        return [respuesta(u, en_lote=True) for u in args[0]]
                    self.sueltas.append(args[0])
                    return respuesta(args[0])
            c = v.VURClient(lambda m: None)
            c.driver = Navegador()
            return c

        def test_lote_y_mismo_resultado(self):
            c = self.cliente()
            r = v.revisar_cadena(c, "020", "1", c.datos_basicos("020", "1"), date(1985, 6, 16))
            self.assertEqual(r["estado"], "NO GRAVADA")
            self.assertEqual(c.driver.lotes, [5])                   # las 5 matrices en un solo lote
            self.assertFalse(any("datosBasicos/tierras/020-3" in u for u in c.driver.sueltas))
            self.assertEqual(c.consultas_cache, 0)                  # no se cuentan como "reutilizadas"

        def test_si_falla_sigue_de_a_una(self):
            c = self.cliente(falla=True)
            r = v.revisar_cadena(c, "020", "1", c.datos_basicos("020", "1"), date(1985, 6, 16))
            self.assertEqual(c.paralelo, 1)
            self.assertTrue(any(u.endswith("datosBasicos/tierras/020-4") for u in c.driver.sueltas))
            self.assertEqual(r["estado"], "NO GRAVADA")
            self.assertTrue(any(p.startswith("020-4 ") for p in r["cadena"]))  # se revisó igual, de a una

    class IndicadorTiempo(unittest.TestCase):
        def test_formatos(self):
            from datetime import datetime, timedelta
            self.assertEqual(v.formato_duracion(42), "42 s")
            self.assertEqual(v.formato_duracion(125), "2 min 05 s")
            self.assertEqual(v.formato_duracion(3725), "1 h 02 min")
            inicio = datetime(2026, 10, 28, 10, 0, 0)
            self.assertTrue(v.resumen_tiempo(inicio, 10, 40).startswith("Tiempo "))
            fin = inicio + timedelta(seconds=100)
            self.assertEqual(v.resumen_tiempo(inicio, 10, 10, fin), "Duración 1 min 40 s · 10,0 s por matrícula")
            en_curso = v.resumen_tiempo(datetime.now() - timedelta(seconds=40), 10, 40)
            self.assertIn("4,0 s por matrícula", en_curso)
            self.assertIn("faltan ~2 min 00 s", en_curso)

    class FolioNoActivo(unittest.TestCase):
        """Pedido del 28/10/2026: si el folio no está activo no se genera paz y salvo."""

        def test_cerrado_lee_solo_sus_anotaciones(self):
            # Desde el 20/11/2026 se leen sus anotaciones (informativo), pero no se suben sus matrices.
            db = dict(db_basico("BELLO"), estadoFolio="CERRADO")
            r = consultar({"008-1": db}, {"008-1": {"textoAnotaciones": [COMPRA, VAL_430]}}, "008", "1")
            self.assertEqual((r["Estado"], r["Confiabilidad"]), (v.ESTADO_FOLIO_NO_ACTIVO, "ALTA"))
            self.assertEqual(r["Cadena_Revisada"], "")             # no se revisó nada más
            self.assertIn("NO SE GENERA PAZ Y SALVO", v.conclusion(r))
            self.assertIn("SUS ANOTACIONES REGISTRAN VALORIZACIÓN", v.conclusion(r))

        def test_activo_o_sin_dato_si_se_consulta(self):
            for estado in ("ACTIVO", ""):
                db = dict(db_basico("BELLO"), estadoFolio=estado)
                r = consultar({"008-1": db}, {"008-1": {"textoAnotaciones": [COMPRA, VAL_430]}}, "008", "1")
                self.assertEqual(r["Estado"], "GRAVADA")

        def test_matriz_cerrada_si_se_revisa(self):
            hijo = db_basico("BELLO", "19/12/2024", ["008-2"])
            madre = dict(db_basico("BELLO", "01/01/1990"), estadoFolio="CERRADO")
            r = consultar({"008-1": hijo, "008-2": madre},
                          {"008-1": {"textoAnotaciones": []}, "008-2": {"textoAnotaciones": [COMPRA, VAL_430]}},
                          "008", "1")
            self.assertEqual((r["Estado"], r["Matricula_Con_Anotacion"]), ("GRAVADA", "008-2"))

    class EnteValorizacion(unittest.TestCase):
        """Caso 020-0036604 (29/10/2026): valorización del Municipio de Rionegro, no de la Gobernación."""
        MUN = an(10, "09-08-1999", "430 VALORIZACION (GRAVAMEN)", ["DE: MUNICIPIO DE RIONEGRO", "A: TITULAR FICTICIO"])
        MUN_CANC = an(15, "06-06-2006", "0842 CANCELACION PROVIDENCIA ADMINISTRATIVA VALORIZACION (CANCELACION)",
                      ["DE: VALORIZACION MUNICIPAL"], cancela=10)
        MUN_VIG = an(18, "22-11-2019", "0212 VALORIZACION (GRAVAMEN)", ["DE: MUNICIPIO DE RIONEGRO NIT. 8909073172"])

        def test_entes(self):
            e = lambda d: v.ente_valorizacion(v.parsear_anotacion(an(1, "01-01-2000", "430 VALORIZACION (GRAVAMEN)", [d])))
            self.assertEqual(e("DE: DEPARTAMENTO DE ANTIOQUIA"), v.ENTE_DEPARTAMENTAL)
            self.assertEqual(e("DE: DEPTO. ADTIVO. VALORIZACION"), v.ENTE_DEPARTAMENTAL)
            self.assertEqual(e("DE: GOBERNACION DE ANTIOQUIA"), v.ENTE_DEPARTAMENTAL)
            self.assertEqual(e("DE: INSTITUTO MUNICIPAL DE PROYECTOS ESPECIALES IMPES"), v.ENTE_MUNICIPAL)
            self.assertEqual(e("DE: MUNICIPIO DE ENVIGADO"), v.ENTE_MUNICIPAL)
            self.assertEqual(e("DE: INVIAS"), v.ENTE_NACIONAL)
            self.assertEqual(e("DE: FIDUCIARIA FICTICIA S.A."), v.ENTE_DESCONOCIDO)

        def test_municipal_se_anota_pero_no_define(self):
            r = consultar({"020-1": db_basico("RIONEGRO")},
                          {"020-1": {"textoAnotaciones": [COMPRA, self.MUN, self.MUN_CANC, self.MUN_VIG]}}, "020", "1")
            self.assertEqual((r["Estado"], r["Confiabilidad"]), ("NO GRAVADA", "ALTA"))
            self.assertIn("MUNICIPAL (MUNICIPIO DE RIONEGRO", r["Valorizacion_Otros_Entes"])
            self.assertIn("[cancelada por la anotación 15]", r["Valorizacion_Otros_Entes"])
            self.assertIn("valorización municipal (informativa)", v.conclusion(r))

        def test_municipal_no_detiene_busqueda_en_la_matriz(self):
            hijo = db_basico("RIONEGRO", "19/12/2024", ["020-2"])
            madre = db_basico("RIONEGRO", "01/01/1990")
            r = consultar({"020-1": hijo, "020-2": madre},
                          {"020-1": {"textoAnotaciones": [COMPRA, self.MUN_VIG]},
                           "020-2": {"textoAnotaciones": [COMPRA, VAL_430]}}, "020", "1")
            self.assertEqual((r["Estado"], r["Matricula_Con_Anotacion"]), ("GRAVADA", "020-2"))
            self.assertIn("020-1", r["Valorizacion_Otros_Entes"])

        def test_invias_compete_con_otro_paz_y_salvo(self):
            inv = an(3, "23-07-2001", "0212 VALORIZACION (GRAVAMEN)", ["DE: INVIAS", "A: TITULAR FICTICIO"])
            r = consultar({"024-1": db_basico("SANTA FE DE ANTIOQUIA")}, {"024-1": {"textoAnotaciones": [COMPRA, inv]}},
                          "024", "1")
            self.assertEqual((r["Estado"], r["Confiabilidad"], r["Ente_Valorizacion"]),
                             ("GRAVADA", "ALTA", "NACIONAL (INVIAS)"))
            self.assertEqual(v.conclusion(r), "VALORIZADA (INVIAS) · anotación en la misma matrícula"
                                              " · paz y salvo INVIAS (otro tipo)")
            r2 = consultar({"024-1": db_basico("SANTA FE DE ANTIOQUIA")},
                           {"024-1": {"textoAnotaciones": [COMPRA, inv, VAL_430]}}, "024", "1")
            self.assertIn("DEPARTAMENTAL E INVIAS", v.conclusion(r2))

        def test_ente_desconocido_se_toma_departamental_y_revisa(self):
            raro = an(5, "01-01-2001", "430 VALORIZACION (GRAVAMEN)", ["DE: FIDUCIARIA FICTICIA S.A.", "A: TITULAR FICTICIO"])
            r = consultar({"020-1": db_basico("RIONEGRO")}, {"020-1": {"textoAnotaciones": [COMPRA, raro]}}, "020", "1")
            self.assertEqual((r["Estado"], r["Confiabilidad"]), ("GRAVADA", "REVISAR"))
            self.assertIn("no se identificó si la valorización es departamental", r["Motivos_Revision"])

    class Actualizacion(unittest.TestCase):
        def test_comparar_versiones(self):
            self.assertGreater(v.version_tupla("2026.10.30-4"), v.version_tupla("2026.10.30-3"))
            self.assertGreater(v.version_tupla("2026.11.1-1"), v.version_tupla("2026.10.30-9"))
            self.assertEqual(v.version_en_texto('x\nVERSION_APLICATIVO = "2026.10.30-4"\n'), "2026.10.30-4")

        def test_validar_rechaza_archivos_malos(self):
            import tempfile
            with tempfile.TemporaryDirectory() as d:
                malo = Path(d) / "a.py"
                malo.write_text("def roto(:\n", encoding="utf-8")
                self.assertFalse(v.validar_programa(malo, probar=False)[0])
                sin_version = Path(d) / "b.py"
                sin_version.write_text("x = 1\n", encoding="utf-8")
                self.assertFalse(v.validar_programa(sin_version, probar=False)[0])
                bueno = Path(d) / "c.py"
                bueno.write_text('VERSION_APLICATIVO = "2026.12.1-1"\n', encoding="utf-8")
                self.assertTrue(v.validar_programa(bueno, probar=False)[0])

    class PerfilOcupado(unittest.TestCase):
        def test_detecta_lockfile_bloqueado_y_limpia_restos(self):
            import tempfile
            with tempfile.TemporaryDirectory() as d:
                self.assertFalse(v.perfil_en_uso(d))
                (Path(d) / "lockfile").write_text("x")
                self.assertFalse(v.perfil_en_uso(d))          # resto de un Chrome cerrado: se borra
                self.assertFalse((Path(d) / "lockfile").exists())
                try:
                    (Path(d) / "SingletonLock").symlink_to("PC-123")
                except OSError:
                    return  # Windows sin permiso para crear enlaces: esa parte solo aplica a Linux/macOS
                self.assertTrue(v.perfil_en_uso(d))           # Chrome abierto (Linux)

    class Conector(unittest.TestCase):
        def test_identificador_sale_de_la_clave_del_manifiesto(self):
            import base64
            import hashlib
            manifiesto = json.loads(v.EXTENSION_CHROME["manifest.json"])
            resumen = hashlib.sha256(base64.b64decode(manifiesto["key"])).hexdigest()[:32]
            self.assertEqual("".join("abcdefghijklmnop"[int(x, 16)] for x in resumen), v.ID_CONECTOR)
            self.assertEqual(manifiesto["version"], v.VERSION_CONECTOR)
            self.assertIn(f"127.0.0.1:{v.PUERTO_CONECTOR}", v.EXTENSION_CHROME["background.js"])

        def test_puente_con_la_extension(self):
            import socket
            import urllib.error
            import urllib.request
            with socket.socket() as libre:
                libre.bind(("127.0.0.1", 0))
                puerto = libre.getsockname()[1]
            origen = "chrome-extension://prueba"
            c = v.ConectorChrome(puerto=puerto, origen=origen)
            self.assertTrue(c.iniciar())
            try:
                def enviar(ruta, datos, de=origen):
                    q = urllib.request.Request(f"http://127.0.0.1:{puerto}{ruta}", data=json.dumps(datos).encode(),
                                               headers={"Origin": de, "Content-Type": "application/json"})
                    directo = urllib.request.build_opener(urllib.request.ProxyHandler({}))  # sin proxy del equipo
                    with directo.open(q, timeout=25) as r:
                        return json.loads(r.read())

                with self.assertRaises(urllib.error.HTTPError):   # otra página no puede hablarle al programa
                    enviar("/sondeo", {}, de="https://pagina-ajena.com")
                self.assertFalse(c.conectado())
                with self.assertRaises(v.WebDriverException):
                    _ = c.window_handles

                def extension_falsa():   # como la 1.0.0: sin identificador de pestaña ni aceptación
                    for _ in range(2):
                        t = enviar("/sondeo", {"url": v.URL_INICIO, "version": "1.0.0"}).get("trabajo")
                        if t:
                            datos = [{"status": 200, "url": u, "tipo": "application/json", "texto": "{}"}
                                     for u in t["urls"]]
                            enviar("/resultado", {"id": t["id"], "datos": datos})
                hilo = threading.Thread(target=extension_falsa, daemon=True)
                hilo.start()
                import time
                for _ in range(100):
                    if c.conectado():
                        break
                    time.sleep(0.05)
                self.assertEqual((c.window_handles, c.current_url, c.version_extension), (["vur"], v.URL_INICIO, "1.0.0"))
                r = c.execute_async_script(v.JS_FETCH, "https://www.vur.gov.co/a")
                self.assertEqual(r["url"], "https://www.vur.gov.co/a")
                rs = c.execute_async_script(v.JS_FETCH_VARIOS, ["https://www.vur.gov.co/b", "https://www.vur.gov.co/c"], 3)
                self.assertEqual([x["url"] for x in rs], ["https://www.vur.gov.co/b", "https://www.vur.gov.co/c"])
                with self.assertRaises(v.JavascriptException):   # no ejecuta código arbitrario
                    c.execute_async_script("return 1")
                hilo.join(5)
            finally:
                c.detener()

        def test_trabajo_pasa_a_otra_pestana_si_la_primera_no_lo_acepta(self):
            import socket
            import time
            import urllib.request
            with socket.socket() as libre:
                libre.bind(("127.0.0.1", 0))
                puerto = libre.getsockname()[1]
            origen = "chrome-extension://prueba"
            c = v.ConectorChrome(puerto=puerto, origen=origen)
            avisos = []
            c.avisar = avisos.append
            self.assertTrue(c.iniciar())
            v.ACEPTACION_CONECTOR_S, aceptacion = 0.5, v.ACEPTACION_CONECTOR_S
            try:
                def enviar(ruta, datos):
                    q = urllib.request.Request(f"http://127.0.0.1:{puerto}{ruta}", data=json.dumps(datos).encode(),
                                               headers={"Origin": origen, "Content-Type": "application/json"})
                    with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(q, timeout=25) as r:
                        return json.loads(r.read())

                recibidos = []

                def pestana_que_muere():   # toma el trabajo y nunca lo acepta (descartada por Chrome)
                    t = enviar("/sondeo", {"url": v.URL_INICIO, "version": "1.1.0", "pestana": "muerta",
                                           "visible": False}).get("trabajo")
                    recibidos.append(("muerta", t and t["id"]))

                def pestana_sana():
                    time.sleep(1.2)   # entra después de que la primera ya tomó el trabajo
                    for _ in range(3):
                        t = enviar("/sondeo", {"url": v.URL_INICIO, "version": "1.1.0", "pestana": "sana",
                                               "visible": True}).get("trabajo")
                        if t:
                            recibidos.append(("sana", t["id"]))
                            enviar("/acepto", {"id": t["id"], "pestana": "sana"})
                            enviar("/resultado", {"id": t["id"], "pestana": "sana",
                                                  "datos": [{"status": 200, "url": u, "tipo": "application/json",
                                                             "texto": "{}"} for u in t["urls"]]})
                            return
                h1 = threading.Thread(target=pestana_que_muere, daemon=True)
                h2 = threading.Thread(target=pestana_sana, daemon=True)
                h1.start()
                time.sleep(0.3)
                h2.start()
                r = c.execute_async_script(v.JS_FETCH, "https://www.vur.gov.co/a")
                self.assertEqual(r["url"], "https://www.vur.gov.co/a")
                h1.join(5)
                h2.join(5)
                self.assertEqual([quien for quien, _ in recibidos], ["muerta", "sana"])
                self.assertEqual(len({i for _, i in recibidos}), 1)   # el mismo trabajo, reasignado
                self.assertTrue(avisos and "no tomó la consulta" in avisos[0])
                self.assertEqual(c.pestanas(), (2, 1))
            finally:
                v.ACEPTACION_CONECTOR_S = aceptacion
                c.detener()

        def test_trabajo_devuelto_por_la_extension_pasa_a_otra_pestana(self):
            import socket
            import time
            import urllib.request
            with socket.socket() as libre:
                libre.bind(("127.0.0.1", 0))
                puerto = libre.getsockname()[1]
            origen = "chrome-extension://prueba"
            c = v.ConectorChrome(puerto=puerto, origen=origen)
            self.assertTrue(c.iniciar())
            try:
                def enviar(ruta, datos):
                    q = urllib.request.Request(f"http://127.0.0.1:{puerto}{ruta}", data=json.dumps(datos).encode(),
                                               headers={"Origin": origen, "Content-Type": "application/json"})
                    with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(q, timeout=25) as r:
                        return json.loads(r.read())

                def cerrada():   # el proceso de fondo recibe el trabajo, ve la pestaña cerrada y lo devuelve
                    t = enviar("/sondeo", {"url": v.URL_INICIO, "version": "1.1.0", "pestana": "cerrada"})["trabajo"]
                    enviar("/devuelvo", {"id": t["id"], "pestana": "cerrada", "motivo": "pestaña no disponible"})
                    enviar("/adios", {"pestana": "cerrada"})

                def sana():
                    time.sleep(0.8)
                    t = enviar("/sondeo", {"url": v.URL_INICIO, "version": "1.1.0", "pestana": "sana"})["trabajo"]
                    enviar("/acepto", {"id": t["id"], "pestana": "sana"})
                    enviar("/resultado", {"id": t["id"], "pestana": "sana", "datos": "ok"})
                for f in (cerrada, sana):
                    threading.Thread(target=f, daemon=True).start()
                    time.sleep(0.2)
                t0 = time.time()
                self.assertEqual(c._encargar({"tipo": "navegar", "url": v.URL_INICIO}, timeout=10), "ok")
                self.assertLess(time.time() - t0, v.ACEPTACION_CONECTOR_S)   # sin esperar los 6 s de aceptación
                time.sleep(0.3)
                self.assertEqual(c.pestanas(), (1, 1))   # la cerrada ya no cuenta
            finally:
                c.detener()

        def test_pestana_oculta_cede_el_trabajo_a_la_visible(self):
            import socket
            import time
            import urllib.request
            with socket.socket() as libre:
                libre.bind(("127.0.0.1", 0))
                puerto = libre.getsockname()[1]
            origen = "chrome-extension://prueba"
            c = v.ConectorChrome(puerto=puerto, origen=origen)
            self.assertTrue(c.iniciar())
            v.PREFERENCIA_VISIBLE_S, preferencia = 1, v.PREFERENCIA_VISIBLE_S
            try:
                def enviar(ruta, datos):
                    q = urllib.request.Request(f"http://127.0.0.1:{puerto}{ruta}", data=json.dumps(datos).encode(),
                                               headers={"Origin": origen, "Content-Type": "application/json"})
                    with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(q, timeout=25) as r:
                        return json.loads(r.read())

                quien = []

                def pestana(nombre, visible, inicio):
                    time.sleep(inicio)
                    for _ in range(4):
                        try:
                            t = enviar("/sondeo", {"url": v.URL_INICIO, "version": "1.1.0", "pestana": nombre,
                                                   "visible": visible}).get("trabajo")
                        except OSError:
                            return   # la prueba ya terminó y apagó el puente
                        if t:
                            quien.append(nombre)
                            enviar("/acepto", {"id": t["id"], "pestana": nombre})
                            enviar("/resultado", {"id": t["id"], "pestana": nombre, "datos": "ok"})
                            return
                hilos = [threading.Thread(target=pestana, args=("visible", True, 0.0), daemon=True),
                         threading.Thread(target=pestana, args=("oculta", False, 0.2), daemon=True)]
                for h in hilos:
                    h.start()
                time.sleep(0.6)   # ambas ya se reportaron; la oculta está cediendo
                c._encargar({"tipo": "navegar", "url": v.URL_INICIO}, timeout=10)
                for h in hilos:
                    h.join(8)
                self.assertEqual(quien, ["visible"])
            finally:
                v.PREFERENCIA_VISIBLE_S = preferencia
                c.detener()

    casos = [c for c in list(locals().values())
             if isinstance(c, type) and issubclass(c, unittest.TestCase)]
    cargador = unittest.TestLoader()
    suite = unittest.TestSuite(cargador.loadTestsFromTestCase(c) for c in casos)
    resultado = unittest.TextTestRunner(verbosity=2).run(suite)
    print("\n" + ("TODAS LAS PRUEBAS PASARON" if resultado.wasSuccessful()
                  else "HAY PRUEBAS FALLIDAS: no use el programa hasta corregirlo"))
    return resultado.wasSuccessful()


# ---------------------------------------------------------------------------
# Recursos incorporados (base64): logo oficial, icono y tipografía Poppins
# ---------------------------------------------------------------------------
# Poppins: Indian Type Foundry, licencia SIL Open Font License 1.1 (texto completo
# en OFL-Poppins.txt, que se recrea junto a las fuentes).

RECURSOS = {
    "conector_icono128.png": """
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
""",
    "logo_gobernacion_app.png": """
iVBORw0KGgoAAAANSUhEUgAAAJ0AAABGCAYAAADW35Y6AAAtIUlEQVR42u19eZhcR3Xv75yqe3uZnn3R7D1Lz6LR7jGObWxkG7yw
2WZRbJL4BcIWEuCFhwPEEMYKEGMgJsQQB8IXAmQxFg48drDBVmy8Im+ytbZGmtGMpNFo9t5u36o674+ekcbCBhO+F95jdL6ve6bv
vV3rr06d86tT1YQVKJu3bEms2XB+ykecbdQKQh/wAKAIhADgLz5ZXPxb+uwsU+lzuPhehHKOAA/MVhACrJx43lJOHoJCgRD3YAMl
XukSnGUVLswe/8LNHxhdie2vV1Jlh4aGeOvWrS7Zvv6s8vZN/+rFK32ICEgAAQCCnHzH4v84+b70Z0kEAgjo5BsERApCCiIMIocy
OBHnln2TLLHE548euh3AO0FkIUKL2Z0B3W+rJBIVcY5VNHrlNVpsCCgCHIGIlqAEEEBCi+BygNAy7BFAyzAiDiCGgw9TyEAXjyEi
8wgpgWKkDX4kAjgDMCDOiReNU2ZmsnIlAW3Fg86LxYTgjHVFVgKwYwiA0ARQrEAgiAissxAIPBUFASBC6ZoTgAAHAUPgWMMU8qjK
3oe1sYfRUTWKmM4jb6J4erYPTxWuBidawKGBMFsXBhrOGaxQWZGgc65IABE50EIwT7lwFjG/HC5bwL4jOzCQugC+F8XPdn8fAy3n
wkUIzxx9AOWqGqubzoMfiZamXhE49mEyR7DGfAMXtz+K6oQBsUJECZwEqC1/AGp0Ho/n3w4Vr4W4UIiYCERnQLeCJAiKrlyxzM0d
x4PP3CnHaJwSVTUoN+UYG9+FjJ5DVaweew89CIsAB+weOGtRW6xHa3kPGuJJmLAIqAh05iAu8r+CC7r2wYv6+NedhCfHixi6OIKp
PPCZn+bxznOewdzED7G/+Ab4WiAicIIVK7xSK04iiMbjsL6FQREnMuN4JvMo3CoP+zJP4qGx78OWA7vzj4OVRkW8FvmyAnZPPYJs
dhbKiyFcOIa2/FfRVLUXRYoCRLioneEXGY8fdnh8vIinRgqor/BxQd1PEcs+A6XjJUeF4c5ouhUkYuAgkD0HH8CxqWGYsAAvGsPq
5DkIEeLIbBrzmIXn+4ipClgbYtaegCOHfOZxzKWncGH7K1E9911sP/E4vj0agc9ZXJJUeOugj6s3RPH0UYsHJx16k2VIlCn06Hm0
H/02HjpeidbGdlDJX1lZbutKBl3OWFMs5iQS+miNdWMmMYWyyho4FmjRaCnrRrBQRLYwjTK/CtXxRoRhHpncDJJV/ciSYOboNvzx
+l3gdZUoGsLonMVXfpbDkakQ16wtx/gs44Exi3e+OIYnjlp87nGHA9M7kQ0+ioPHX4qWSMoBEDmj6VaGZLI5G41UWFfr0awUJFk3
iILJwycfPkdwsLgLlC8gCh8WBuMLB1CmE4hwFJMnjuLs5kG8MTWM+cICvv44cCIXorc+gt9fU4Z79hfx3d1FHJ1nnJi12Hnc4va0
RVhkpKoJydgMEtE9mA1i7iQZeMam++0Xn/fI/hNfl0eOfQ21XoCZuTSK+SdQrUIcmtuF3OHd2Lh3BOVhCB8hYKYwmTsMqwNkaBwL
c/+C5tgYtu0somgd1tR5GD5hcOuDsxASHJ8BsgFQUeXhK3tDjM9YVKCITD7EAzMax80o1pXdwwBAJGc03W+3bAUAzBd/RsH8Xm6P
MGYmj8KVM7Tv4ccjw8gjgW4uoKOYw3GXwzwRKrVDlQIW7AG0x4G+aIBIpBx/8dJKnAgI/3nEocFzyHs+vjOcw6bqEG1VHl7eEsE3
hwM0RgUXtPoYaFBorSBYFhw7ukAEhog7A7qVIPmCxqq4lqlsCOszGuIe9s0TquIJmGIZairzUO1xRFuimDeArwhVUYcODzgrU8Ql
T+RQviqK4ZoIPvJwDkSMpipGZaVCZV0Uo0GIyakQqTIPUR8oMOPxWYftEwZiDN79ogRSNZ4RODBhxdEnKxJ0sbxBc2jE04L6KsFC
LoP+RBRHwhgSfoCmYgE2olFeRpicEzSXAVaAjpjFFTaC+P1z+OHDB/HkJdW45vx6vHatByUWIRRu3004mlP4/mGHhjJg6GyFxnIP
PZUMAeHxCYOnJoooeKVFtZXIm6wo0G3FEICtmM02y+HxfrAXQYWaRYIz0JxHJi/YVJFF20IBhahDnW+wXzSiniACiw0JQndtG3af
pbAvO4UHHhYc3J/G5Vv7UFHOGE7PYWHfFN5xaTtGAkZrBfCGDRGgaAHnAAHaUoxX98WwY18JdLwCgbcyebq6BZqrmaKjuXWYmt+E
CDl4CxkI5lBWcKhZeBIVeho1s3E0uVlUh0XUxwUX1pQhny3D2reWo2GuHfEHovirL9yBb987jeu2NGLkaBbHx6dxfLYeFS6Ccge4
osCGCooFAoILHTwCogorVlaU9zq06EhEOE9NlWla234XKsuOYMHFMCeVmJMkHgv6sHu+AffMnY3vTlyF7PwlWBg/B5eXV6LKeJie
O4Z4Iof6qiJSqypRqerw5W+MIjsbIhYlRDyCsw79oUGNEzARFJUiUxiAIoJA4FbugsQKXQYzQN5qNNgCkjQPRwIFQAkQQQAVZpFT
MRSoEqP51VDl9TirnUG8CiItGDvciPTBJHbfq3BZy4Uoi3Thkafm0NWSQGdnNepr4qB8CBNYPNe6PhHAxCuVpluhC/4MaTRW1gRx
PBlULc65BIDAzsCzBZBSCELGhsqDuPG8HahNFJHhSXiexg/v8/Dd7xbgpxmbX9qDvsu7EYnci4YGQl1XM/yoBpRCIZTnXnMQgAV0
RtOtIOnLWrkoa2Rsvht7wib4VJrqHDGUCxGFwbyLoSt+DB9/8c+wpmEBxijEI0WsasjjyFQGw6MzgBIUMY76mv1Y1xvB9FQIlQ0R
YUJggcCcikCW5eAjQGjlxpmsMNANAQBaOaTduRR/I/siWGjwYrQww0GRwJcQGyrH8OkL78eFyeMwpmSXOcsAEa6+grAqpWFrLdpX
x5CbywESoLhg0CICrYBs3oKEsRhnDKJSYOhiiDvsIghXorpbYZRJSX6YWY/5hQswo6uhycIBUHAIJYIgtKg0U3jX6km8uDMOUyAo
RRAnUFrgLDA3WofXXHgxOjvHEMvn8J93pFD5R0+hsw9whhEWHZyR57DlaIUGqJ+x6TBqqsG2zCktEAGYgYLVqHJH8Ye9T6DJTWNm
jGBNHEQM5wRKCeZmPdx9Rz2OjLYg1T+NjgaF4acY+58uYG7aA3tFwBIcMxQrLBTk51wFXlRvi6FNZ6bXlVXxUq8TA0EIrPV247YL
78aNl42ip8fDgV1ZHD0SQHmlCTC0Cnf/WyPuub0F41ML0Ik8lCpDc7IB8TKFmUmFpQg5gkATwdolB+WULbfswxnQrTQREIgEoWWs
j6fxuUsfwhVr5yEgJHsTsEWHR386jTAUKN9i/5MxPP6TRgQ6i5bOKLrXVQAcYn5hHzxl4PKJkqdKJY81CCxmM+aUu7q4SdGd9CRW
rqZbkdMrwrAEOyKYYhHnNuzB6voQxkSg2SHZHsWl1zQhGuESUBxh/2M1KMzGkUppXH5lAwSzGD+4E9PHpxHa7pMaTQQgJlQnvZKW
FDm5tXE5ZeKcPQO6lSTWFoWdAwnASmNiPo+du4cRrahHRZmPyrIo1m2qAKyDtUBYJJyYdsgUs6jI+ghygFMTyMyPwORqEeQ9cCwA
qES+MQn+x4VlIADiHEQEzLyMNhHkgtAAgHWLmDwDut9uMcX1zrPGAgTtKezIb8LTJ3Zik9qLqVwEh8cSqK9vQndbHCICzYKXbTkG
qvQwvDOHmckcmrtq4ekESBmcdfFRpNblAMuLphrBE7dkNZ6iS6TE2EGAmXlbXDb1riitt7JsuhtvFADwqoMZgswIAQpGjlIfbj7w
Jnxx70uwe6oKWs3g+PFDODCWBysFZkJVvY+XXN6ES19jULQ7YYwBKR+xqnmsPv8o6hrzEHvqFIBFeJ1OmoAZVCwK4Hj6zPS6EmRx
Hpved/t4Xf1bh5m4SwBRbHFUUvjyZBLfOjGF/she/EHH3VAqjWyuCYlYFeASiEbGkVqdgQkLyOSzaOwoR13tAiK+j6hf0mRE/Gxe
Dli8TpDS+RNqPg+TCezBxZGw4jaErUDvVQjp9LxPxafZGiwdl+ORRcxXyOgm3F+8BH+z73UYz8ShzTAmJvdgLrcLlVUH0dJWQHl1
BVgB1dWM2lqNRIJATHi+9YVnGW1MyOZxbPyY3lXC3MrrgZUX1bVll8KuXRLvXluJSNWV8CKaSj4nlc4msfCVw5Q04/HJJrDJo6V8
Fr5MYnIaiEbLARtFRfkUKhMzpQOXXInwWw6u0+Eni/tcWTEPj+M/P3nzodvGF+bNjfduP8PT/dbLtjscABQmhu9CIfsYWJEsWl+l
VVKGE8BnizFeg8+MvQl/9rO34lsjm2DMcexLDyMTTCISzYK1BrEGaQZzSdsxE5hKa6zLF/lFAMWg6Tnrho+G33hobCzvPjzEWIEL
YyszvGZoiLF1q2t8/Z//iTT2fE50zAGWSpYXnaQ1CAIhRigaCBZwdd2P8ZY12xG3WRhJIBZLIBrx4Uc8EJUOTlSKURaPIBHj0olO
DiXvVJzjqFKP73E7bvj8+Mt/8IP0pJSszBUHupUZNL39XgA3kqr5q7Qqa3sRlVd1iRNLpUPoTp2AuBgOp8iCvSj2FHqwP9cGrRWU
KiC0WYTFeWRzGcxm5rGQmUMuO4m56Rks5BmkI4hGPBGCUx7R0Ukb3PtQ4QOf/uLOh2UITNtX5qrEig0kXNJ2La9870W2Nfk1V1bT
INY4IuKShfdzVhmIgKL1oClETWQeNf4CylUOER0AKEUfN0RmsalyN/pjw0iQRVmiXtqay20kEtXbd+S/eOmbH/4TEZglx/YM6FYe
8hjY6pqv+eA7bG3r37louYIzruRjEi2ZZEvkLqhkBAsAAw3rAFm84hYbkxwQ11lsqhmWl9U9Kuuiu6S9FurQ8ar7br+bfv/Ldzxz
2LlFBmWFilrZoNsuEKGFLS99rKL7d4rw/ZfAj3giYktYo9LbIvAWwzFBKMXfabLw2MEjhwhbeGzhKysWHo1kVsmDM+vlQNCtTozN
Pnho+963fPYb48NDQ+CLL17ZUXUrXNOdbAMBgJYtH3qPrW74S1deWw1rXenoQiJCifGVk4v3Sx7p8sV8Kk2X4gQkwuwpMUUUT0z8
aObA9Dvx8Cf3D2GIt2KrW+kNrs5g7iTwaGHXfz5Ynux9gpi7of126AiTiAg5BxLBScwtf4cIRIjECUPAShFrlsz0jD2e/nTN3m+/
b2bHfxweGhrirdvPAO6Mpju9LUoehKy69DUNqFv3h5So+n3xytYhlmApnXINiBMBZMnOIyJaJOlAJoAU5qcll/lBePzgF2Z/8I/b
T9emZ+QM6J7XqwWA5guvarONay+jsvILDOtNpP0W5UerHEifdD6dzdl8flLB7HPF/AMyNXbPiR/8430AHEQWaT86A7gzoHsB7TI0
REvgA8DVl13VosL6hnhNXVPAFAcADeu0zU9N5aYnvMkHx2d2DM+dbNahD/Oy75+RM/IraL2hIX7BY1OESs+fGcxnNN2v3h7ynNeH
hp67vbbeKCe91zNyRs4MwP/PKIRf0BG/6P4Lvbf8GfoF36NfEyC/rC4n0+vsbFnf1dZ29v+lvOiX1POX1ZFeYL6/Tt/hVyjf6WV6
weXl57kmy16nJ/DL7p9+j5/n3vJnTr9Gp011P78Q+sIBsDzd56qvAoBUqrHeOX5X4Fz54nP8K+T169T9F6X1QussLyD952qP5xr4
z3f/l5XxBZf3ucLV3ebNA4mJiXyzUpx/5pkDh09LwA12dVVmRVaJ72f27t17ZOn+wMCAn0gkokEQsIiETz31VBaLWz0HAF+vWuUF
VVXcqJRMApifn7djY2OFc1tbo/MVFQqYBFBf3LVr19IPrXIqlfLS6XSwrEE4mUz6IyMjwbJyLZHc9vRK9/X1NRNRYhXzke27dmUA
0MDAgBeLxWTHjh3h0ndEys7z2O2qNLlHxk8djkkDAwPeYnnotPzcae2iNg8MxGY9T4dhaHaV8jq5JJtMJv3KykqVCAJGLWCOV9Ij
6UfyWPrx2NMG/pYtW2jbtm0n6zMA+LtKP0B7shyDg4NeIrFDZmbWR4IgYKWUAECiWGQu1IUPjYUG2IHFPAQA1q5duyqTyVTV10dP
PPronqnT26u/v79WpFAn4k/t27fvxDJALtX5pEeeSqUimzZtMgDwzDPPqGX9hs2bN+t7773X0nMcH/9z6jGZTL4GcG9joogA2jn3
iDHur48cOTJV6vDWa4XwFiXMQqSZ1SPMfFM6nZ5sa2v7MyJ3tSI16+CYhLKa1T+kDx3a3t7a+ufE9CqlKAeAxCHmQA97nvd5Uww+
CqZVBBTEWSJSTyYqKm8OgqAqCHKfFHH/MDp65G4AqCsv741UlL/LGHvLxMTEQQC6ra3lY8xMIyOH/2IJRK2tAzVaZ66H0EuUUgJn
C468zxw8mP5OT0/3u0wQysHR0c+mUo31Yei/l0AXKqKChSMW+urwyMiX29vbK621f6MUPTA6OvZFANTU1BTTmv/CWrnzyJEjTyx2
hu3u7rjGGvtWEPIljplno5q/sid98K6enp6uMCzeDEgVU+mIKHGIksFnhsdH/gOnnQLb3t76IYCb6+vrr9+xY0euoqKipqqq8lMi
7uHDh8c/vwSCZGfy/b72x0ncZcaZZmetAbEwc0SxfjQ0Zp9SUnfgwMjHUqlURbFY+J9EdDkzWSKQCN1+MFb2RezaFZ7b2ho9SvR2
R7haK4Zzohj0TeV5n02n09Tc3PjhYtF8/8SJE/ctAa5YyP81WN2pta60YXhJx+Guv9iO7Wbz5s1Vhw4N3worD46Mjf39aQP2pPpn
AJJMJq8WMVuNcXcWQ/u2vAneS4INUd+7GQB1dra/xglutE5uD0LzNsDeYE3xbGfMp7dsuUMRST+Ao1bCj4Sh+zggswb2rzckN1SB
qB9ER33l30LMf8+aPq21/loY5sodZKNS3jc0qVuY9Fcd3Evz+ezbnXMx5+TlROpjGzdurAdAyvOqROQcESkHgK6urtVEeJ2IXJtM
JtctaVylMjc5584D2Q86kTeHzv5IJLxldWr1Js3cJSR9AGDDyMdE5Dxj7Q2O6B3WypeN2A8lk63XAAATXiwiH0smkxsBiOd5EQJd
ICINywerczIAUjBGPiJCH2fIWL5ob+vp6fkd51xMRDZoon9nxZ8Cqc8o5k9ZjceWaRkGgO7u7jYRvAYkW2ZnZzcCoPJyHQdwPoCP
p1KpTQAklUopWHsOAM9j9Tnf9z/DpOqV4gWt+SYVk38VkVaABwmAtfZDAK6CCT9GZN9iDG61xr27PZP5YwAyoeg9AvwhBLeEoX2L
teHfOLFvCoL8ewBAEZ/vedy6BJzKbFY5yDkuDBuIXBuYzh1PjSsAOHTo0MXO2auEcW0qlao43bTRi43mNm/erEcOHXwTK/0fo6Mj
/7j0QHd36x8T8as3btxYNz01+VaA/2388NgXFm/v62hpeZeBuf2JJz54NsBZRTRycGRkBwB0t3fDwnw6LJuNco4KzuGJPen0XctV
bUdH/QZQZNrzqr6+Z8+OowDQ3tGaEut6WVufCD8TQWx2dvo9AG7wy8ocnCsYlHbIi9grmdV2ImgiugrAEwsLC+uJ3PlK0ZsPHhx7
ZDGrTyaTSePEVZG4kD2V6+zsXG9MeIEI/nBsbOzRpTq1tja3g/mPPKV2WGd3QyRO4t6fSqXeCMCGYRAwswGAzQC2AxARq1kdPDR2
Mr+ftrY214ZFeavnR29lpsl4eeXXFk2O57KNFsEbXsmMZ5zDA8YUrwHwgMsJq3IcAslsGAYfbG1tvS6dTheTbW0hs0w/s3f/T4kI
qVT3G8XiiX370t8vacyOVwI83796dU8ul3mltXL9+Pix7y/mub8t2VarCdesWdOzPbNQuNLY4k1Hjkx8a/F+uq2jOSIG72tMNv5v
WGTI0SmyuxmgCQpAsM6JASSoTFeWdouQXOlAX2DQgIhcBOBbz2nTpdPpRq25wfeiDwHglpaWZmNMTyYTini429q5aitSr5juWkSt
AmDzxqSjKnLYFovdROKsuFf3prqsAyqLJnyFhv7url3Dx9ra2iIAXtvR0RFjDz4solr73w+CYNpaE19YOPKqllWr9ivP6xaLyylC
t8ViMQqCzDRAX7TWfaSjo+N/5/P5rOdpba0Nm5qa4mLlfNb6FudCBbj3tra2xgB0gVUmCMyBxbISADcyMvJpAOjp6byKhAqhMauJ
KENE6eV1IpJ7SeRlZG0rtMqTuH9wIu+ztnhdTU39l09MTtBzU8PiDQG8tZSOAfCgdXIdGRNxzlZlMvMfSaW6JpxDRCmVnZ+f/+rE
xMTxUwMf+tAhbBbhbVqrvRD5TGtra00ikQgLhaxzTn9SxL3d8/jNAD7ryLExogDw5Zdf7qXT+z0HGzmpVdgRoGyxWGwFkBGRR5Y5
SU5becwpeu3CQnCOs8aFYf6xZe3gPI4+ZpSxvrFNwgiFhZ89UogdRNgBIlA7sMOkUqmuYjHfGS5kb9SVla8XZ14HyLdLkYanplUC
AKOMB5BmZgsASqFXKX6jUurdEZIvE7luAgXWWrvc8GRmYUboyOnFVUZxzpGI5EiwV8gNrlvX0yXiQsD5SkmZAiWYVTmASCkdiYrI
K0XxtVbc65k4KcLDItowU6K+vv5+Znenc/bDZWVlVQBZrXWgtT4L7Aa05j7P8zqttWvicf8sZg4ZDOaq5d4xBgYGEq961WB8yZJ1
znnMMFrrpQYp2VuiAgHZxVPEomVedBTgW5zD2xcWplc7kaxzTmFRy53KQ2TrMs1FBHcy+F3ARKqMiMqUorhmjkWjjpdP0SMjHWsA
d5bv+12+7w86cV2a6MLx8fEioGJKqcMA3ywib+7u7l4DoaxaBOzk5KQrnc/j5HSDn9kpZrKe59lne5aeACTOuah1QLF4EhgGgI3F
Yo4AGBE+zSOnI6VUTjluXCLHrQ2vBKguVl19NmtV50Re1NXV3La8nnopsfV9q44fODCXCcOwD8CPRkfHtwP4SUdHcx/A/+x5Oh+G
NmCP1wJ4aKmTtNZVTqRFa3/C2nADFH0/PXzo5hKBP8T/9E9fvGd+3lyktVewVrYdODDyt8+eXjs2MPNMNBq/IZ1O71rUVF8WsS8F
8E1mFgDegle4NVGMn2PD8G0AAqWUx8wvExErgotK27nIBIG9gpm/ba2JAPM1AE7upA9t+L7htDvApANLVpPnjYrYSmN0DYC5JQ2g
FNZaCw2tjkNEW6Xio6Oj323vaHt5ENobmNnzPOVKXhqwfftS57Jd3uEi6PM8dYRZhZZk2iQS7x958snZ56ce3JUAi4ic7ZwBM/Kk
6PLmquZHAxRCIpcYHR39cUdH+wNhWLyBiKKkl4AyCMJPiFgv47ZKm3E9T58oFm0FESUBPLlk2IuWJiZEleJdzrEvEmubm5sbrq7u
qmxsjFQtLCwknbMM4ARAEa09b6luakIJa0QF5KAgZGE2b96cGBk5dDER8kqp3yXiqA3DGNi/BMA/L+W7hGC+666nssWi/a4xxbd0
dHT8TiqV0uvXdzWA/D8ToV6lyo8D8k1y8s7+/u7Bwbe9TfX399cy04eJOBOPxx9x4JiAkps2bUr29Kzr+upX//kqIqol0mPOuYjn
qd5169b1rV6/elN/f//g4OBgu1JKaa1jkUjEA0BjY2N5gTvCzLEwhAeQb4yJTKen5wG+2cG9GpBupVSSSF7C7H9g48ZNb0hvHHyD
7/k3gHB5NBrNKkXHtK+H1q/vakilroj09nZfbcNwS2jtMMCaRMrCfH4HQGNKFT7Q29tbNzg4qFpbW9cK8Cda6x85546DKOac41Jj
qU+Idb0icik0CgAokxlcPCEbLIL6DRs2dKRSqe7Ozs4/0Eq/nkj/iw8EAKoi+cy5qzesXjOwYWDj+rPP3tQ/ONi0NPoHBgZqILiM
Wd104KwD11ZUVP0ee96fifC5tsyuYYJzjjUAikRin2TmXoG82lGJDZirH2Uw+0LkLdE0IsJgVBTbu3cT0R7Afbi/v7/pbYODuru7
OyXirnfAk23XvWk7ET0djUY+2NbW11xdHWnIZrN/RyS3kcKDR46MPwmocSK+pr29vWn9+vVlWus/IOb6RFTvAlwUgD189PA5ItJs
Ld6U9v3rNm7csAWa/llr/7VDdwz5SzPAswjQIAhuA+NHDvYfrDPfXFhwXyNW7PmRu8iHx6w/T6TuKRTtF+Z+cvfXi2HxTlbc6yLR
9+3cuXMGzk2LuHNn5mZuNTbzOQe6Xnnev+v+/u1CsmBtcXMms/C5QiZ/S1AMPjczM3M926glUUcAf4njIVLqsHNIEJGAaFxEQgFo
dHT0QWb9GTCNEVEvsZqMRKrv2bZtm8W2bVYnO3+otHccQHsslrgegtZMTr4p2PuN0NoPae3fmt6//z4HLIB5dmJiIsusPiSCVmPC
O2fmZu7wPO+LxOpnWuu/E8kSE00QUWHRKxuxpD7qBMNKuyIASezYUdpEDT0ZmjA1Nz/3OWvDvwfhraa28m8PHDjwg5BInHXZYmj/
spDJ/10+m7slMzt9G7L51y0Rsblcbp2AZkNd8UNsg92xY0cY0ZH7AdpvimY1sR4hsnkAsnfv3kNa8yeIeISFcwCksn3SEcsxEpo+
Se4qzJDQifQPfhD4Pj5ErLhYDO68e256mxP3L2A6KDWxm7Zv3WryEgwR8ZT2itvAwSeIpUtEotrT/vr1G+IU8f6WNcWI5Ttz83Pf
AuHdmtWte/eOHHIWeYDGnMEgM983Njb2DHbtKm7btq1oJPq9XBBEP3/9l1KnEf30LPK8valuMNna9HupjtRmABo1qMAQokvmSX97
+2Cyufna7o6OyzegsmrZdF3jAz0+0OcD/dXA0lyOcqAWQLcP9C6++tGCVgi8+GvQhHuglxHg5T2tsZbU9/ZFkEA9nn38vQ+gGU2D
dQmg/llkOjGAVQ34vXdUA0A7Kqt7k8krutvafre3Kdl/6tn2aqCiZqn+fUB5Z3v7y7rb2q7pamw7+1TDbFFlwCpgi7+UxxDAQLwJ
qSsizybyayoipfr1+UAfgPqTY3rwbV4UaFtsm6VXfyLRWH8yqz//YnnXeesbnl0fAH9aXost76kBUA9sji5rI47VoBV3ILaURhnQ
gKtwqj/e9v5KNA3WLTXcIBDv6+6+uKOt+ZpkdfN5ALzldO0VSEV6Onpekmxuvra3s/NFnXWdvanOzj86B6kKAGhEor5zVfurUu0t
W5K1Tf2nonHuSGxMXVC/EYl6ABWnraSpc3t6WoY+//n4SaXS/o6LB2PNq14O+PBZtBeEQkoFQrDka7ILhajRDroiiliglDMGpHXB
kDXsmGzR+qy0R77vpBg4scYS2AGAdYa18jzxFLnAWIvQOCERcQIhcb7VVCaeFMlYo7QUlGFfw7eWIr44W1apTGbO2QgrV/Dhq5C0
tWKFrfN9YD4D60e0JSJFJNAMKgaGEuXsFXIa4kKlVFC0IhIaJbC+0xEmZw2DYSO+8m1AZJ0lzwsgIgzignURsGLHykkh58jTyhGL
WJFIGFJBTGjYh3PWMStWWrEmIWVCJ2AHWFgnrMhXjgErRCosWoFzxOQAhiYh40UUmBnOANGEU2FGyDpVJK9kovqOle+cQqVgbgZG
+YpIiSMryoGZCtaVsTKZKCCOKChYriQiG1UiRORHnc0tOFGKfGdZGXG6LFa0NnTWgqyYCGmlLdhpYwBnnYpEA3LWEbGyzrCIs1oo
4sgpY13o+dEiKwUXFHUoYURFYmKicRcLCuLCUMLQqVh5mSo6A+MALYFExA+5zI/MzGSm8sPD/07tl1/YpNq8FABoVqSUInGnDsol
LjUAjIElFvaIsXS/SGLPskLCoh8DVIRJWMiYpe+SGGNAxKIUkxSF0AHYPiuYBGSfLnJGW+jSmCusMn60I0c6HSUZZQIKgI6CrBMg
RKiEFEcIulQeYk9MoYBIfW1YVhtT82PH2AWw2GSFjygtRxRBG9giiWslg1ohHoHxNrAvniMatWL2e1ARR+IUAQa4QIN2WaEJK9BA
GIkQbQhKbfCEFRSjZOGcbTJGWo0SJxQlRVLlsz6sYfYAuGjRATxhILNSlON+KE4R90LDhBEaJlFFRbbXCpmiw15FYCsuqa10OVbW
ldrXeFCPEqNggCoNWmPFlLEgBHRckexlQtrARsQ5huH1ylN7mSjrRFSRnCODdg1JGoVJD2qYSeAYAYDVVqibxO5gQWeIUn8oUr4Q
ohpmozlJqDEpJ9aRjgEyLoSdiuCRWGfFIxaRIhloaA1orWGMKfm/y1xhIcdskc1MTD39Gw1l2dTYmFzT0rEh1ZzctCaZXP1fTac/
2X/uxo0bLwWAVUBZEktTzClZv6qr4QogMtA00P7rlrsJiA9UtNa8kGeTlcmqnmTXK7qT3Venalpaf9GzXWWrGv7LbVDX33T64nx/
eXPtAF5YOf87pcTTyX/jawsUBNTX19c8Xxa7LevJR11M/WnBU1/o6uq6dWBgIPGcEbmny5bSIn97e3s1YnhDYIMCAESTrdcUW5re
vvzRvg0bOgrV+uPjZ511Dmrxxt7e3rrnIC3oOa8JCEPPjk6Jpjpfmavz37sYJfzzzy+Vrbv7LKqlO5zGG+DhClMd+beO7o6rniuv
rq6uHlsX/VhjY2P9CyrbMule090W1sonetev7zhlZ4Fda/UrXH/i8uet12/idZKn++8NXxQQJBxQWjlWSnl/vW/fvvvXrl3bn8vN
f8Va259KnbPPYnILi8Sj0bLvPUN0qLe3d02hUKjXmtcq5T22f9v++5qbO/qiUZ+UUp8qFubc6tWrk9lsVpGYls7O1OsA2+R5hdtt
NmuY0RDmcjNKqR+Xl5fPdXV1tQP2FURsjHHfGaGRY6lU6jIrdh0cRnO53PcmaCK7tFqQSqUqjDFXKSBw1gw4oTi2bnVdXV0vdmTO
U6B060Ud39m+fbsBYJPJZJSsucE5ua+2vvbjO3bsCDs7O9+sWV0+dKN8+47VAxvDMNwMYM459x9huOBEIlXHjh0zmzZtap5bmLsS
DhSl6F27aNdwamBgtQRBg3FuwFPRB7WWaGCCc33l320DOyNSrDVhuDnZmXy5p3h/euvBu9AbPslam9bW1lgkErlSRJLM/ESa0nfj
N/gzs7+Jfa8EQGoqKiqIcKUmHq1ubs6YQmEjRLoR4bvJ5f6UgFVELrTWvbaiom5YJPyU1qrbOcwR4U319Q2HnQuurqmv9Z98/Mn7
4/GKLURyibV02PP4f2itjoDcgIh3udbebhE5Wyl10NrwDYXCwiHn6APM5APoVIpfWV/foFnkD5xgLyBXRaN+ZHp69vGliI6qqooP
K6LzCDQngteLc3vq6poKIPMehqSd40symYVV09MzOwCgsbF2tTX2WmPdx/bu3TsJgGdnZ59qaW29f/fO284ummDIOZoQcmcT6EJm
/0lrzdkVFZVPi7V/RaAyYhczsNdVN1TvRGhuIOIXEeBE7PUENBHEh6PfVTqy05jCy4mkkUlNEak31dfXz1hrN4QuTEZ9f6OIvJTZ
SxO5P6qvbzg8NTV1aFls5H/79PqbmdeZnTGmLAjD6ySb/YAx4U0CTKhAYtaa8621zzinnrLWdhAFFzrnTjDLZw8ePHiTteZ7YRC8
jpl5YXbW27JlixIRJSKaWbS17qF0Ov3xYmDeJYIyEfMSQHLOOc85x87xiwGRAwcOvj+TyV3PTN8h8odDR19xjveIs3nnZMn+ks7O
zm4Rd5Zy8pfpgwc/7cTdSWAVBvlXWSOWnXpKxB0IQ/OKrq6uCgAgQwkQF6y1xcXBzQDczp07Z/Jh9iIiPDQ8vP+jpmjezyztRPI7
AM1oTS+1YnPpAwfem04fugGQo2TkJVbcXGCCLw0PD39IxE0L8OV0evi9QmI0oV2ET2gduXV4ePgTWus7w7BwmbU2CotoJKLuB+jr
IuaQc05r59p/0zbdb0REhJTS80rrT/oL0f/lsXo3nKwqGNMDR8Ja92jNL2JWDzPzYecwMz5+fBQArJURAeIiosLQFbZt22ZFbNFa
G1prXRgUDwPA2NhYHiwT1rpKIjKlbBESqTLAngCAiYmJbFVV7Q9E8n0i9jql5MUgxca4k9Eg8Xi8UoSzew8dGlvM/6A4iIOLMHM5
+/ol2tdRpegn2WzWAMAC0WER8WKx2KrFGD/T3d29uqene6uIlBnjRkoh8p2TTlwmDMNqOFMwRsoBHsNJ/49HRVw5gbLkKNPU1BRl
5mmt9VRy8+YoEQWOQmEtmbIyNQYAJghGnBMFQIjE5vP2QhF5vae8Ac0qgFLFFQs6gDxmzu2a3JWJlpU9JYQIFOaFMEZC92jt/ysA
X+vIPBG629qar+rr6+vQWl1FLE8xo6AZ529cvbrH8/yXMyPGLMbz/VesWbNmdW9v7wWwlPJY73ZAQsQwIHFjgkNisba/v3uwr6/v
8unp6Vudk2s9hWHP874EuIJS1Da06CjkcrlRBvze7u7XbtiwoUMzbxER1lofIqEj8XjiS6ZIewHl9/f3BwBoPJ0eA+hB59yf9/b2
rh8YSA0YY95nQ/FFaA/gLl3X09N1dGzsVWKQYNZPOlC1UpGniWhDKpU6t7+/f61z9gJmTkNcObPTSikhSBmVlrsAQsxaiDO2bW4u
85pNm1YnoehKzfoo4AISWwPYyxTwXS/ifdOKixFJw28SdL+xs0yi0agfjUZTRPTo1NTUZCKRIKW4P0Lq/qK1B5Tit4u4S0WwK5vN
3qc1vYxZrXLOvsI5LHie/7fWyjhILgWpFxGTAfCIc3aUSTUR87nO2Vc4kTv9SOQuJrQx66eU0lUAfV2siwj4zSJu0Dm+A5CfWLGX
OSsvAtMME8f2P5F+9Pjs8ezs7Gy2uqZmDpDrQmM2gaQIoscWFhb+3Y/4Lzam+LuA6xTB15544onDS7ZSZSV2KPLXgOha59xLRTBm
nb0pCIKnfO2tMSTXArSBgH9irX8mYjt939smYhQzv9E5+zJY92OhuTuVincze0/E4/EpEKes9R6OFjJzTOgl4qdFJEHMXcbIFc5Z
a6z7ZDTq1wr0MWNcGkTXAK5XRE44wK+urrl/enraYKXtghsYGPBlGR0yODjoDQ4OektUSDKZbASAurp4U3t765caGxuTi9fU8jQW
o1MBgLZs2aIWw+6rllMjmzdv1kNDQ7yUPgCs6upqaG9vrz4ZDZtMVvU399eWwt1bY6fvIamtrS1vamqqW0rvVHh5e1MqlYo8L1eX
TDYu1WW5tLe3N3V1dVUulf20NKtXrTrF2y2Wm5blTcvrtaiVVVtbW/NSuTdv3qyXaJ3Ozs5VAwP1CQBoamqK48yWy1+8ta2ioqKm
paXtf1ZWVlY/x+6mXyWtX7Q/hP4L6dCv+Pn58qJfs2wvpH7/z8j/AQK3X7wXtnUpAAAAAElFTkSuQmCC
""",
    "icono_vur.ico": """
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
/59W0P8C59hJipQJoosAAAAASUVORK5CYII=
""",
    "Poppins-Regular.ttf": """
AAEAAAAMAIAAAwBAR1BPU0R0THUAAD64AAAAHkdTVUIfQCdhAAA+2AAAAC5PUy8yWeqfAAAAAUgAAABgY21hcLKy0wgAAAUQAAAA
1GdseWYyXireAAAHnAAAMzJoZWFkLrMAywAAAMwAAAA2aGhlYQx1AtgAAAEEAAAAJGhtdHjVjiiZAAABqAAAA2hsb2Nh8UXlZgAA
BeQAAAG2bWF4cAFcASwAAAEoAAAAIG5hbWUlg0NzAAA60AAAAdxwb3N0qV1zlgAAPKwAAAILAAEAAAAEAQYtIAebXw889QgDA+gA
AAAA2KSpvgAAAADnABM2/e39xAoHBCkAAAAHAAIAAAAAAAAAAQAABBr+ogBkCe397fluCgcAAQAAAAAAAAAAAAAAAAAAANoAAQAA
ANoAlQAMAHYABgABAAIAHgAGAAAAZAAAAAMAAgAEA1MBkAAFAAACigJYAAAASwKKAlgAAAFeADIBSAAAAAAFAAAAAAAAAAAAAAcA
AAAAAAAAAAAAAABJVEZPAMAAACIVBBr+ogBkBG8CcyAAAJMAAAAAAiQCugAAACAABAH0AAAAAAAAAQsAAAELAAABKgBYASQAIwNI
ACECbgA8AvcAKgLjACUAnwAjAcYAbAHGACEB5gA9AqsAVwDG//4CJwA6ANIALAHcADUCdAA+AUAAJgI/ADMCTQAxAnUAKAJ0AEkC
ewBJAiIAIQJ3ADwCdgBJANUALAEIABcCKwBUAtMAZQIbAF4CDAAlA/UASAKiACECZQBNAwQAKwLDAE0CAQBNAfgATQMKACsCtABN
APYATQISACkCVwBNAbAATQNdAE0CvwBNAxIAKwJDAE0DFAArAmAATQJLADkCHQAiAqMASwKkABYD0AAXAm0ALQJIABMCHQAuAacA
hQKSAIMBpwBuAnUAJQLdAGkBAQARAqQAKwKkAE0CXwArAqQAKwJsACsBSQAXAqQAKwKAAE0A9gA+APj/5QIDAE0A9gBNBAYATQKA
AE0CgAArAqQATQKkACsBdQBNAgoALwFsABoCgABIAjEADAM0AAwB3wANAjMADAHHACkBzgBpASMAZAHOAEQCBwAlAQsAAAEqAFgC
mQBBAmwALAIZAD8CUwAZASMAZAI/AC4BOgAXAxgAMQHCACEBzQAtAooAKQInADoB/QA0AYMAEQGaABwCrgBYAUoAHgFMABcA9wAR
AoUATQJUAB8A1AAvARAAEQDEABkBtAAhAc0AMgKAACYCowAkAsUAIwIHAC4CogAhAqIAIQKiACECogAhAqIAIQKiACEDhAAMAwQA
KwIBAE0CAQBNAgEATQIBAE0A9gAHAPYABwD2//AA9v/1AtUACQK/AE0DEgArAxIAKwMSACsDEgArAxIAKwKDAGcDEgAjAqMASwKj
AEsCowBLAqMASwJIABMCQwBNAqkAPAKkACsCpAArAqQAKwKkACsCpAArAqQAKwRJACsCXwArAmwAKwJsACsCbAArAmwAKwD2AAcA
9gAHAPb/8AD2//UCfgArAoAATQKAACsCgAArAoAAKwKAACsCgAArApEATgKAACYCgABIAoAASAKAAEgCgABIAjMADAKkAE0CMwAM
APYATQQ+ACsEOAArANsAIAE3ABEA8wAPAVkAEQKlAEwDdQBMANsAGADbACAAuv/+AXwAGAF8ACABXv/+AZwAUwJFACwBGAAtARgA
MgHuAAkDKwAZAw0AGQInAEwB3AA1AAAAAgAAAAMAAAAUAAMAAQAAABQABADAAAAALAAgAAQADAAAAA0AfgD/ATEBUwK8AsYC2gLc
IBQgGiAeICIgJiA6IEQgrCEiIhIiFf//AAAAAAANACAAoAExAVICvALGAtoC3CATIBggHCAiICYgOSBEIKwhIiISIhX//wAB//X/
4//C/5H/cf4J/gD97f3s4Lbgs+Cy4K/grOCa4JHgKt+13sbexAABAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
AAAAAAAAAAAAAAAmACYAJgAmAEQAVwCGANQBIwFuAXsBmAG2AdgB7QH7AgMCGQIpAlUCZAKLAskC5QMXA1ADZAOvA+gD9AQABBAE
JAQ0BGkEzQTnBR8FTQVwBYYFmgXOBecF9AYQBioGOQZWBmwGnQa9BvUHHQdeB3AHkQemB8QH4Af3CAwIHggtCD4IUAhdCGoIoAjW
CQEJNwlrCYgJzgnxCg4KNApMClkKjwqwCuELFwtNC2MLowvBC+QL9gwUDC4MRAxZDJsMpwzpDRANEA0tDV0NlQ3TDfoODQ5qDo8O
4w8SDysPOg9CD40Pmg/CD9sQAxA+EEsQbxCIEJEQrhC9EOkRAhEtEWcRvRHyEf4SChIWEiISLhI6El4SoRKtErkSxRLREt0S6RL1
EwETLBM4E0QTUBNcE2gTdBOOE9YT4hPuE/oUBhQSFDUUfxSLFJcUoxSvFLsUxxUnFWcVcxV/FYsVlxWiFa0VuBXDFgcWExYfFisW
NxZDFk8WfBbBFs0W2RblFvEW/RczFz4XSxeLF+cX7xf/GCUYTxhcGGkYdhiDGI8Yohi1GMcY3RjtGP0ZDRkdGV4ZhBmRGZkAAAAF
AAAAAAH0ArwAAwAGAAkADAAPAAARIREhASEXAzcnAREHEycHAfT+DAGk/qyqyKqqAZCqjKqqArz9RAKK//7U///+AgH+//7U//8A
AgBY//oA0gK5AAMADwAAEwMjAxImNTQ2MzIWFRQGI8MLTAsbJCQaGSMjGQK5/gwB9P1BJBoaJCQaGiQAAgAjAlUBAAMcAAMABwAA
EwcjJzMHIyd5Cz8M3Qs/DAMcx8fHxwACACEAAAMRAuQAGwAfAAABBzMVIwcjNyMHIzcjNTM3IzUzNzMHMzczBzMVIyMHMwJ1Joqb
K1cr0itXK52uJpusK1cr0itXK4vz0ibSAcy0UMjIyMhQtFDIyMjIULQAAwA8/6kCDwMUACQAKwAyAAAkBgYHFSM1JiYnMxYWFzUu
AjU0Njc1MxUWFhcjJiYnFR4CFQAWFzUGBhUSNjU0JicVAg8wXUE2W3IBYQQ3MkNSOnFeNlVoCGEFNCtCUzn+ijo4ND7ePTw3j1c6
BFFRCGVOKj4I+hEkTEBRagZTUwdfTCM5CfQRI0xBARU0EecFOTP+RUIuMTUQ7AAABQAq//QCzALFAAsADwAbACcAMwAAEjYzMhYV
FAYjIiY1JQEjAQQGFRQWMzI2NTQmIxI2MzIWFRQGIyImNTYGFRQWMzI2NTQmIypSQEBSUkBAUgJI/mtaAZX+gicnIiIoKCLtUkBA
UVFAQFJvKCgiIigoIgJ0UVFERVFRRYr9RgK6LS8uLjAxLS4v/kJRUUVEUlFFXS8uLS8vLS4vAAACACX/9ALbAscAKAAxAAAhJwYG
IyImJjU0NjcmJjU0NjYzMhYWByM2JiMiBhUUFhcXNzczBwYHFyQ2NycGFRQWMwJkWzN0SUhvPVNRIBwtVDc2UCgCWwEwJigxISfQ
EkRiUhEXnf50VyfNgFVEXDUzNGBASW8gJkAmLEcoKksuKS8tIx44KdEcco4eIZ1CKizOMWo7TgABACMCVQB7AxwAAwAAEwcjJ3sM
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
Oyo7Ljw+LTwqPR0dPSo8LD92Pzc3QD84OD4AAQAZAAACOwK5ABgAAAEzFQcHFTMVIxUjNSM1MzUnJzUzAzMTEzMBl4mtG8jIW8jI
HKyJpWarq2YBf0ICNCdDnZ1DJzQCQgE6/qABYAAAAgBk/5YAvwMbAAMABwAAEzMRIxMjETNkW1tbW1sDG/6G/fUBewACAC7/PAIR
AsgANQBBAAAkFhUUBgYjIiYnMxYWMzI2NTQmJicmJjU0NjcmJjU0NjYzMhYXIyYmIyIGFRQWFhcWFhUUBgcmFjMyNjU0JiMiBhUB
ujkxXT5cdQJbBDs5NjsdREBmY0dDMzkxXT9cdAJbAzs5NjwdREBlZEZE/FJFQ09SRERPSEAvK0gqV04tOCsrGSUhFSJURjhXExk/
LytIKlhOLDkrKRolIhUhVEY4VhVyQkMwMkBCMAACABcCbgEjAtcACwAXAAASJjU0NjMyFhUUBiMyJjU0NjMyFhUUBiM2Hx8WFR8f
FYweHhYWHx8WAm4eFhYfHxYWHh4WFh8fFhYeAAMAMf/6AucCwAAPAB8AOgAAABYWFRQGBiMiJiY1NDY2Mw4CFRQWFjMyNjY1NCYm
Iw4CFRQWFjMyNjcjBiMiJjU0NjMyFhczJiYjAfKeV1eeZWaeWFieZl2KSkqKXVyJSkqJXD5jOjpjPEtuFFQeWzxMTDwsQA1UE25M
AsBboWdnoVtboWdnoVsoT45eXY9QUI9dXo5PUzhpRkZpOVFEU1ZPUFYrKEdOAAIAIQFbAZMCxQASAB4AABI2NjMyFhc1MxEjNQYG
IyImJjUWFjMyNjU0JiMiBhUhLEwvL0MRSEgQQy4wTSxLQC8wQEAwL0ACRlItJR49/qI8HSUvUzU6REM5OUNCOQACAC0AeAGbAdYA
BQALAAA3JzczBxczJzczBxeNYGBZY2NbX19aY2N4r6+vr6+vr68AAAEAKQDcAl4BsAAFAAABFSM1ITUCXlv+JgGw1IxI//8AOgFI
AckBlQACABAAAAAEADQBKQHJAsIADwAbACkAMgAAABYWFRQGBiMiJiY1NDY2MxI2NTQmIyIGFRQWMzYGBxcHJyMVIzUzMhYVBzMy
NjU0JiMjATlcNDRcOjtcNDRcO0hZWUhJV1dJWhkWOD8wETRgIil3KQsPDwspAsI1XTo6XjU1Xjo6XTX+j1xJSVxcSUlctyEHUwFQ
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
AloBlQADAAABFSE1Alr98gGVTU0AAQBMAUgDKQGVAAMAAAEVITUDKf0jAZVNTQABABgB1gC5ArkAAwAAEyM3M35mYEEB1uMAAAEA
IAHWAMACuQADAAATMwcjW2VgQAK54wAAAf/+/5AAnwBzAAMAADczByM6ZWBBc+MAAgAYAdYBWwK5AAMABwAAEyM3MxcjNzN+ZmBB
Z2ZgQQHW4+PjAAACACAB1gFiArkAAwAHAAATMwcjNzMHI1tlYEDdZWBBArnj4+MAAAL//v+QAUMAcwADAAcAADczByM3MwcjOWZg
QeBlYEFz4+PjAAEAUwDTAUkByAALAAA2JjU0NjMyFhUUBiOaR0czNEhINNNHMzRHRzQzRwD//wAs//oCHQB2ACMAEQC7AAAAIwAR
AXcAAAACABEAAAABAC0AeADmAdYABQAANyc3MwcXjWBgWWNjeK+vr68AAAEAMgB4AOsB1gAFAAATJzMXByOVY1lgYFkBJ6+vrwAA
AQAJAAAB+QK6AAMAAAEBIwEB+f5rWwGVArr9RgK6AAABABn/+gMHAsIALgAAJDY3MwYGIyImJyM1MyY1NDcjNTM+AjMyFhcjJiYj
IgYHMxUjBhUUFzMVIxYWMwIRbR1sJqpxdrQiYVMDA1NgFmGHT3GqJmwdbExUfRvs/AME++sdfVFMQj1kbYJtQBoaGRg/SW89bmU+
QlZMPxgZHRdASlMAAgAZAWAC1QLAAAcAFAAAEzMVIxEjEyMlESMnByMDESMRMxMTGfJVSAFWArxDAW0zbEJdbXACwDj+2AEoOP6g
//8BA/79AWD+9QELAAEATAFIAdsBlQADAAABFSE1Adv+cQGVTU3//wA1/1YBoQOuAAIAEgAAAAAAAAAIAGYAAwABBAkAAACiANQA
AwABBAkAAQAOAMYAAwABBAkAAgAOALgAAwABBAkAAwA8AHwAAwABBAkABAAeAF4AAwABBAkABQAKAFQAAwABBAkABgAeADYAAwAB
BAkADgA2AAAAaAB0AHQAcABzADoALwAvAHMAYwByAGkAcAB0AHMALgBzAGkAbAAuAG8AcgBnAC8ATwBGAEwAUABvAHAAcABpAG4A
cwAtAFIAZQBnAHUAbABhAHIANAAuADAAMAA0AFAAbwBwAHAAaQBuAHMAIABSAGUAZwB1AGwAYQByAEkAVABGAE8AOwAgAFAAbwBw
AHAAaQBuAHMAIABSAGUAZwB1AGwAYQByADsAIAA0AC4AMAAwADQAYgA4AFIAZQBnAHUAbABhAHIAUABvAHAAcABpAG4AcwBDAG8A
cAB5AHIAaQBnAGgAdAAgADIAMAAyADAAIABUAGgAZQAgAFAAbwBwAHAAaQBuAHMAIABQAHIAbwBqAGUAYwB0ACAAQQB1AHQAaABv
AHIAcwAgACgAaAB0AHQAcABzADoALwAvAGcAaQB0AGgAdQBiAC4AYwBvAG0ALwBpAHQAZgBvAHUAbgBkAHIAeQAvAFAAbwBwAHAA
aQBuAHMAKQACAAAAAAAA/7UAMgAAAAAAAAAAAAAAAAAAAAAAAAAAANoAAAECAQMAAwAEAAUABgAHAAgACQAKAAsADAANAA4ADwAQ
ABEAEgATABQAFQAWABcAGAAZABoAGwAcAB0AHgAfACAAIQAiACMAJAAlACYAJwAoACkAKgArACwALQAuAC8AMAAxADIAMwA0ADUA
NgA3ADgAOQA6ADsAPAA9AD4APwBAAEEAQgBDAEQARQBGAEcASABJAEoASwBMAE0ATgBPAFAAUQBSAFMAVABVAFYAVwBYAFkAWgBb
AFwAXQBeAF8AYABhAQQAowCEAIUAvQCWAOgAhgCOAIsAnQCpAKQBBQCKANoAgwCTAPIA8wCNAQYAiADDAN4A8QCeAKoA9QD0APYA
ogCtAMkAxwCuAGIAYwCQAGQAywBlAMgAygDPAMwAzQDOAOkAZgDTANAA0QCvAGcA8ACRANYA1ADVAGgA6wDtAIkAagBpAGsAbQBs
AG4AoABvAHEAcAByAHMAdQB0AHYAdwDqAHgAegB5AHsAfQB8ALgAoQB/AH4AgACBAOwA7gC6ANcAsACxAQcA2ADdANkAsgCzALYA
twDEALQAtQDFAIcAqwC+AL8AvAEIAIwA7wEJBE5VTEwCQ1IHdW5pMDBBMAd1bmkwMEFEB3VuaTAwQjUHdW5pMDJCQwRFdXJvB3Vu
aTIyMTUAAAEAAAAKABwAHAABREZMVAAIAAQAAAAA//8AAAAAAAAAAQAAAAoALAAsAANERkxUABhkZXYyABRkZXZhABQAAAAAAAQA
AAAA//8AAAAAAAA=
""",
    "Poppins-Bold.ttf": """
AAEAAAAMAIAAAwBAR1BPU0R0THUAAD1sAAAAHkdTVUIfQCdhAAA9jAAAAC5PUy8yWyOiAAAAAUgAAABgY21hcLKy0wgAAAUQAAAA
1GdseWbsn7cbAAAHnAAAMf5oZWFkLjsA3gAAAMwAAAA2aGhlYQv8AjIAAAEEAAAAJGhtdHj2wSFGAAABqAAAA2hsb2NhzuTDOgAA
BeQAAAG2bWF4cAFcASUAAAEoAAAAIG5hbWUiZ0DZAAA5nAAAAcRwb3N0qV1zlgAAO2AAAAILAAEAAAAEAQbAoUjrXw889QgDA+gA
AAAA2KSpyAAAAADnABM2/c79ogmtBFQAAQAHAAIAAAAAAAAAAQAABBr+ogBkCZ39zvkYCa0AAQAAAAAAAAAAAAAAAAAAANoAAQAA
ANoAkAAMAHQABgABAAIAHgAGAAAAZAAAAAMAAgAEA2kCvAAFAAACigJYAAAASwKKAlgAAAFeADIBTgAAAAAIAAAAAAAAAAAAAAcA
AAAAAAAAAAAAAABJVEZPAKAAACIVBBr+ogBkBG8CcyAAAJMAAAAAAi4CwQAAACAABAH0AAAAAAAAANQAAADUAAABiABfAZsAKAOI
ABQCkgAsA2YAHwMeACQA3QAoAd0AVwHdAAcCFgBKAnQAOwEfABoCRAA0ARoAKAHFAAoCjAAtAXgAGwI7ACUCXQAqAqUAMQKKAFQC
fQA+AhcAHAKIADYCZwA0ARwAKAFbADICJwA5ArgARAIdAD8CGgAaBDgASQLhABACkwA+AvoAIQLXAD4CHQA+AiMAPgL6ACEC2wA+
AScAPgJCABoCuQA+Ad0APgOWAD4C8AA+AxIAIQJwAD4DFAAhAowAPgJnACoCTwAYAsEAOwLaAAkEHAAZAssAGAKfAAcCVAAyAf4A
eAMiALcB/gBaAsUAHgMMAFUBIwAKAqcAHAKnAD4CXQAcAqcAHAJoABwBaAARAqcAHAKiAD4BJwAuASb/4QJqAD4BJwA+BCMAPgKi
AD4CfQAcAqcAPgKnABwBrAA+Ai4AIAGWABUCogA5AnIACQNiAAQCTAAFAnj//wHwAB8B8wBbASMAPAHzAEcCfAAcANQAAAGIAF8C
dwAqApcAJAJBADwCnwAHAX0AaQJLAB4BbwAKAwsAJgHVABkCLQAtAs0ALwJEADQCAgAnAaQACgHPABkCdQA8AX8AIgF2AA8BBQAK
AsEASwLEABwBKwAyATkACgD5ABQBygAZAi0AMgMSACgDNQAoA3sAMgIaACIC4QAQAuEAEALhABAC4QAQAuEAEALhABADuwAGAvoA
IQIdAD4CHQA+Ah0APgIdAD4BJwAXAScAFwEn//kBJ//mAtwABALwAD4DEgAhAxIAIQMSACEDEgAhAxIAIQJ9AEUDEgAWAsEAOwLB
ADsCwQA7AsEAOwKfAAcCcAA+AvgAMQKnABwCpwAcAqcAHAKnABwCpwAcAqcAHAQtABwCXQAcAmgAHAJoABwCaAAcAmgAHAFBACQB
QQAkAUEABgFB//MCgAAcAqIAPgJ9ABwCfQAcAn0AHAJ9ABwCfQAcAmMANQJ1AA0CogA5AqIAOQKiADkCogA5Anj//wKnAD4CeP//
AUEASwQnACEEEQAcAToAMQFKAAoBBgAJAZoABQK3AEYDogBGAToAJgE6ADEBJAAZAh0AJgIdADECCAAaAfUAZAL4ACgBUQAtAVEA
MgI6AAoDHAAUA3MAGwIfADQBxQAKAAAAAgAAAAMAAAAUAAMAAQAAABQABADAAAAALAAgAAQADAAAAA0AfgD/ATEBUwK8AsYC2gLc
IBQgGiAeICIgJiA6IEQgrCEiIhIiFf//AAAAAAANACAAoAExAVICvALGAtoC3CATIBggHCAiICYgOSBEIKwhIiISIhX//wAB//X/
4//C/5H/cf4J/gD97f3s4Lbgs+Cy4K/grOCa4JHgKt+13sbexAABAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA
AAAAAAAAAAAAAAAmACYAJgAmAEUAWQCJANQBHQFoAXUBkgGwAdIB5wH1Af0CEwIjAkwCXAKFAsMC3QMPA0kDXAOlA98D6wP3BAcE
GwQrBGEEwQTbBQ4FOQVdBXMFhwW3BdAF3QX5BhIGIQY9BlMGfwajBtUG/gc8B04HbweDB6EHuwfRB+YH+AgHCBkIKwg4CEUIdQil
CM0I/QkvCU8JjwmxCc4J9AoLChgKTAptCpgKyAr+CxYLVQtyC5ULpwvFC98L9QwJDE4MWgyfDMYMxgzjDRINRw2FDaoNvQ4RDjYO
ig62Ds8O3w7nDy4POw9jD3wPoA/VD+IQBRAiECsQSBBXEIMQnBDHEP0RThGFEZERnRGpEbURwRHNEfASMBI8EkgSVBJgEmwSeBKE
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
LwI6JWNrIyh8b0luPsG1vrk7YDnAMy8wNjUuLzYAAAEAHAAAAf8C2QAGAAABAyMTITUhAf/7r/7+yQHjAlr9pgJHkgAAAwA2//IC
UgLpABoAJgAyAAASNTQ2NjMyFhYVFAYHFhYVFAYGIyImJjU0Njc2JiMiBhUUFjMyNjUGBhUUFjMyNjU0JiNHOHJTU3E4Mys2Okh7
S0t7SDo19S8nJy8wJiYwhTo5MDA3OS4Bums2WTU1WTY2UBcaWz1HZzY2Z0c+WxmsLS4pJy0uJ80zLSo2NiosNAACADT//QI5AusA
GwAnAAA2MzI2NQYGIyImJjU0NjYzMhYVFAYGIyImJiczNjY1NCYjIgYVFBYz9E01LBZML0BkOT1xTZR2L29gTGs5BJ59MjQsLDMz
MIdeah8iNWlLSm48uLOCqVg8Yju/MywwNDUuKzUA//8AKP/4APMCSQAiABEAAAAHABEAAAGX//8AMv9/ARACQQAnABEAHQGPAAIA
DxgAAAEAOQCBAdsCOwAFAAAlJzczBxcBBMvL18zMgd3d3d0AAgBEAJMCdAIpAAMABwAAARUhNQUVITUCdP3QAjD90AIpl5f/l5cA
AAEAPwCBAeECOwAFAAATMxcHIzc/18vL18wCO93d3QAAAgAa//gB9wLlABcAIwAAABYVFAYHByMnMzI2NTQmIyIGFSMmNjYzAiY1
NDYzMhYVFAYjAXaBe2UFlgU8TVEmIiQooQI3bU1vOTktLDk5LALlcGZeaQFLuiYyIygpIz1iOf0TNScoNjYoJzUAAgBJ/x8D7wKc
ADcARAAAABYWFRQGBiMiJicGBiMiJjU0NjYzMhc3MwcGFRQzMjY1NCYjIgYGFRQWMzI3FwYjIiYmNTQ2NjMCNjY1NCYjIgYVFBYz
AuCwXztzTzVFDBxYNEpVPGpCVB4JiiwDJzAzkYNwt2iNf2NOG2J6cq1ejvmaUjEdJiEsOiIhApxZoWlVklcqJicrWU1JgU48NfsS
Dix7UHOCbLtweYYkbStYomyX9Yv92CI5ISIrTDQhKAAAAgAQAAAC0gK+AAcACgAAJSEHIxMzEyMLAgHz/voqs/7G/rVWV1Z8fAK+
/UIBAAEB/v8AAAMAPgAAAm4CvgAOABcAIAAAABYVFAYjIREhMhYVFAYHJzMyNjU0JiMjEjY1NCYjIxUzAiRKe27+uQE8a3lBNv5w
Ki0tKnCpLzErfH4BW189WGcCvmJUPlIQOiUkJCb+VSclJSqbAAEAIf/7As8CxgAbAAASNjYzMhYXIyYmIyIGFRQWMzI2NzMGBiMi
JiY1IVqhZn2yHrwVTTFPYmJPMU0VvB6yfWahWgHIo1uEciwublxcbi4scoNbomgAAgA+AAACtQK+AAoAEwAAABYWFRQGBiMhESES
NjU0JiMjETMBtKZbW6du/vkBB1ZsbGFRUQK+WJ9oZ6BYAr791mphYWz+aAAAAQA+AAAB7AK+AAsAABMVMxUjFSEVIREhFenl5QED
/lIBrgI1joSaiQK+iQABAD4AAAIHAr4ACQAAARUhFTMVIxEjEQIH/uLW1qsCvomUhf7kAr4AAQAh//sC2QLGAB8AAAEmJiMiBhUU
FjMyNjcjNSEVDgIjIiYmNTQ2NjMyFhcCEBNHMFNkaVw/VxTZAXQTW4xYaKNbW6Jofq0cAeAjJW1bYW1APH6fQG5EW6JoaKNbemwA
AQA+AAACngK+AAsAAAERIxEhESMRMxEhEQKeq/72q6sBCgK+/UIBIf7fAr7+7QETAAABAD4AAADpAr4AAwAAExEjEemrAr79QgK+
AAEAGv/5AfYCvgAPAAABERQGIyImNTMUFjMyNjURAfZ9am+GqiQiHyICvv4ib3h+dCwtKCYB3gAAAQA+AAACpgK+AAoAACEDESMR
MxETMwEBAdXsq6vqyf7wARoBNv7KAr7+zAE0/qj+mgABAD4AAAHJAr4ABQAANzMVIREz6eD+dauEhAK+AAABAD4AAANZAr4ADAAA
AREjEQMjAxEjETMTEwNZq52KnqvKxcMCvv1CAaX+WwGm/loCvv4aAeYAAAEAPgAAArICvgAJAAAhIwERIxEzAREzArKr/uKrqwEe
qwGx/k8Cvv5NAbMAAgAh//kC8QLIAA8AGwAABCYmNTQ2NjMyFhYVFAYGIzY2NTQmIyIGFRQWMwEnpWFhpWNjpV9gpGNUZWVUVWVl
VQdcpWdnpFxcpGdnpVyccFxdb25eXW8AAAIAPgAAAlUCvgAMABUAAAAGBiMjFSMRITIWFhUGNjU0JiMjFTMCVTh0VmqrARVUdDre
MDAxXV0Bn2U+/AK+OmZCWC4qKi6wAAIAIf+IAwECyAATAB8AAAUnBiMiJiY1NDY2MzIWFhUUBgcXABYzMjY1NCYjIgYVAjJaKCZj
pWFhpWNjpV9JQZr9z2VVVGVlVFVleHkIXKVnZ6RcXKRnWpUxuQF8b3BcXW9uXgACAD4AAAJlAr4ADgAXAAAhAyMRIxEhMhYWFRQG
BxMBMzI2NTQmIyMBpJIpqwEfU3U6T02i/oRqLy8vL2oBCf73Ar46ZT5Gbhf+6gGCLiooLgAAAQAq//kCPALIACoAABYmJiczFhYz
MjY1NCYmJy4CNTQ2MzIWFyMmJiMiBhUUFhceAhUUBgYj73pJArYELiUmLCMzL0RWPo5ydI4FuQIuJB8mQEREVT49dE8HMmJFJykj
HxoiFg4VKlJCYm9vYyInIR8iJhYXKlA/PGI6AAEAGAAAAjcCvgAHAAABFSMRIxEjNQI3uqu6Ar6J/csCNYkAAAEAO//5AocCvgAT
AAATERQWMzI2NREzERQGBiMiJiY1EeY+PDxAq1CHU1ODTAK+/lw/REQ/AaT+XV6CQkGDXgGjAAEACQAAAtECvgAGAAABAyMDMxMT
AtH51vm2rq8Cvv1CAr797gISAAABABkAAAQEAr4ADAAAAQMjAwMjAzMTEzMTEwQEt89wdM+yt2V9vHhmAr79QgHO/jICvv4BAf/+
AQH/AAABABgAAAKzAr4ACwAAIScHIxMDMxc3MwMTAeyPfsLh5seNfMLf6NfXAWUBWdTU/p7+pAAAAQAHAAACmAK+AAgAAAEDFSM1
AzMTEwKY86vzwoiHAr7+KujoAdb+2gEmAAABADIAAAIiAr4ACQAANyEVITUBITUhFfQBLv4QASz+1AHwjIyCAbCMggABAHj/LwGk
A5EABwAAARUjETMVIREBpIyM/tQDkYr8s4sEYgABALf/RQJoA7YAAwAABQEzAQHD/vSlAQy7BHH7jwABAFr/LwGGA5EABwAABSE1
MxEjNSEBhv7UjIwBLNGLA02KAAABAB4ApQKnAsAABgAANyMTMxMjA8qs8qbxrJilAhv95QFVAAABAFX/MwLB/9cAAwAABRUhNQLB
/ZQppKQAAAEACgJUAPsDPgADAAATFSc1+/ECynZlhQAAAgAc//gCaQI2ABIAHgAAEjY2MzIWFzUzESM1BgYjIiYmNSQmIyIGFRQW
MzI2NRxBcEU7WRirqxlZO0RwQQGiRzMzR0czM0cBboJGMCdP/dJPJzBHg1Y/SklAQEtKQAAAAgA+//gCiwLkABIAHgAAADYzMhYW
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
FAYGIyImJzMWMzI1NCYmJyYmNTQ2NyY1NDY2MzIWFyMmIyIVFBYWFxYWFRQGByY2NTQmIyIGFRQWMwIJN2hHZXgEqQQ2OBs/P1JU
MzhHN2hHZXgEqQQ2OBs/P1JUMzh2LS0mJi0tJiNQM1IuZ1ZFMRUgIhsjWT0yTxU7UDNSLmdWRTEVICIbI1k9MUsaSC0hIS0tISEt
AAIACgJsAWUC/wALABcAABImNTQ2MzIWFRQGIzImNTQ2MzIWFRQGIzQqKh8gKisfqSoqHyAqKx8CbCofHysqIB8qKh8fKyogHyoA
AwAm//kC5gLIAA8AHwA6AAAAFhYVFAYGIyImJjU0NjYzDgIVFBYWMzI2NjU0JiYjDgIVFBYWMzI2NyMGIyImNTQ2MzIWFzMmJiMB
7aBZWaBnZ6BZWaBnWYRHR4RZWYRHR4RZP2U5OWVAT3IQkxEyJSoqJRkjB5MQcVACyFukaGikXFykaGikWzhKiVxbiktLiltciUpO
N2ZERGY3WkoxODY2OBoXTFgAAgAZAV0BtwLHABAAHAAAEjY2MzIXNTMRIzUGIyImJjUWFjMyNjU0JiMiBhUZLEwuTimBgSdNME0s
hSwgICwsICAsAklSLDEs/qAqLyxSNyYqKyUlKislAAIALQB4AgAB1gAFAAsAADcnNzMHFzMnNzMHF4FUVJ5XV0NUVJ5XV3ivr6+v
r6+vrwAAAQAvALQClgG6AAUAAAERIzUhNQKWq/5EAbr++oSCAP//ADQBGAHsAaYAAgAQAAAABAAnARkB2gLJAA8AGwApADAAAAAW
FhUUBgYjIiYmNTQ2NjMSNjU0JiMiBhUUFjM2BgcXIycjFSM1MzIWFQczMjU0IyMBQGM3N2M/P2M4OGM/SFZWSEhWVkhhFRIzUigG
SG8jKnUcEBAcAsk3Yj8+Yzc3Yz4/Yjf+iFhISFhYSEhYsyAIUkpK1CYfFA8OAAEACgJ0AZoC6gADAAABFSE1AZr+cALqdnYAAgAZ
AVsBtgLFAAwAGAAAEjYzMhYVFAYjIiYmNSQmIyIGFRQWMzI2NRlyXV1xcVw9XjUBGSweHywtHx4rAmRhYVNTYy1SNyouLisrLS0r
AAABADwAbwI6AnIADwAAARUzFSE1MzUjNTM1MxUzFQGMrv4Crq6uoq4BZV+Xl1+YdXWYAAEAIgFgAWECygAWAAATMxUhNTc2NTQm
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
Byc3JzcXNxcHFwHIi4lviYVwhYNwhYxqi4pui4VvhYVuhYwAAAMAFv/5AvwCyAAYACAAKAAAARYWFRQGBiMiJicHIzcmJjU0NjYz
Mhc3MwAXASYjIgYVJCcBFjMyNjUCmCouYKRjPG0tNWhkKy9hpWN4XjVo/dMcAQguPFVlAXMb/vguPFRlAlIve0dnpVwiITtuL3xH
Z6RcQjr+XjIBIx5uXkMx/t4ecFz//wA7//kChwPQACIAOAAAAAcAQwDaAJL//wA7//kChwPQACIAOAAAAAcAdgDaAJL//wA7//kC
hwOrACIAOAAAAAcAxgC8AJL//wA7//kChwORACIAOAAAAAcAagCpAJL//wAHAAACmAPQACIAPAAAAAcAdgDJAJIAAgA+AAACVQK+
AA4AFwAAAAYGIyMVIxEzFTMyFhYVBjY1NCYjIxUzAlU4dFZqq6lsVHQ63jAwMV1dASVkPIUCvoI5Y0BaMCoqMLQAAAEAMf/2AsgD
AAA3AAASNjYzMhYWFRQGBw4CFRQWFxYWFRQGBiMiJiczFhYzMjY1NCYnJiY1NDY3NjY1NCYjIgYVESMRMUWAV0tzPygjAxYKIzlN
QzZjQWN6DJ0EJh8bHSIxVkkfHxkYMio1NKoCW2o7MVQxLT8iAxcRBw4YFR1OPDVQLWNcHyQWFhcfER89LR8wIRsjFB8jNjL99gIW
AP//ABz/+AJpAz4AIgBEAAAAAwBDANAAAP//ABz/+AJpAz4AIgBEAAAAAwB2ANAAAP//ABz/+AJpAxkAIgBEAAAAAwDGALIAAP//
ABz/+AJpAvEAIgBEAAAAAwDIAIoAAP//ABz/+AJpAv8AIgBEAAAAAwBqAJ8AAP//ABz/+AJpA0kAIgBEAAAAAwDHANQAAAADABz/
+AQRAjYAKQAwADwAAAAHIRYWMzI2NzMGBiMiJicVIzUGBiMiJiY1NDY2MzIWFzUzFTYzMhYWFScmJiMiBgcGNjU0JiMiBhUUFjME
EQX+YgdDLig0C7YVfFk8XxujG1o5RXBBQXJGOFgdoT15SHE/rwFEMy9ECfdHRzMzR0czAQwcNzgeGlVsLylQUCgwR4NWVoJGLCpO
TlZFflImLzc0MrpKQEBKSUBASwABABz+8QJAAjYAKgAAJDczBgYHFTIWFRQGIyM1MzI2NTQmIyM1JiY1NDY2MzIWFyMmIyIGFRQW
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
AAAAAgARAAAAAQAtAHgBHwHWAAUAADcnNzMHF4FUVJ5XV3ivr6+vAAABADIAeAEkAdYABQAAEyczFwcjiVeeVFSeASevr68AAAEA
CgAAAjACwAADAAABASMBAjD+f6UBgQLA/UACwAAAAQAU//sC/wLGAC0AACQ2NzMGBiMiJicjNTMmNTQ3IzUzNjYzMhYXIyYmIyIG
BzMVIwYVFBczFSMWFjMB4UwWvB6yfXyzIU4/AQE/TyGze32yHrwWTDEwTBenwwEBw6kXTTGXLityg4JvWQkSEwpaboGEcistKida
CRQSCVkpLAACABsBYwNGAsIABwAUAAATIRUjFyM3IyURIycHIycVIxEzFzcbASBTAXwBUwMrcQNSU1JtpkdSAsJj/Pxj/qHJydPT
AV/JyQABADQBGAHsAaYAAwAAARUhNQHs/kgBpo6O//8ACv9FAbsDtgACABIAAAAAAAAACABmAAMAAQQJAAAAogC8AAMAAQQJAAEA
DgCuAAMAAQQJAAIACACmAAMAAQQJAAMANgBwAAMAAQQJAAQAGABYAAMAAQQJAAUACgBOAAMAAQQJAAYAGAA2AAMAAQQJAA4ANgAA
AGgAdAB0AHAAcwA6AC8ALwBzAGMAcgBpAHAAdABzAC4AcwBpAGwALgBvAHIAZwAvAE8ARgBMAFAAbwBwAHAAaQBuAHMALQBCAG8A
bABkADQALgAwADAANABQAG8AcABwAGkAbgBzACAAQgBvAGwAZABJAFQARgBPADsAIABQAG8AcABwAGkAbgBzACAAQgBvAGwAZAA7
ACAANAAuADAAMAA0AGIAOABCAG8AbABkAFAAbwBwAHAAaQBuAHMAQwBvAHAAeQByAGkAZwBoAHQAIAAyADAAMgAwACAAVABoAGUA
IABQAG8AcABwAGkAbgBzACAAUAByAG8AagBlAGMAdAAgAEEAdQB0AGgAbwByAHMAIAAoAGgAdAB0AHAAcwA6AC8ALwBnAGkAdABo
AHUAYgAuAGMAbwBtAC8AaQB0AGYAbwB1AG4AZAByAHkALwBQAG8AcABwAGkAbgBzACkAAgAAAAAAAP+1ADIAAAAAAAAAAAAAAAAA
AAAAAAAAAADaAAABAgEDAAMABAAFAAYABwAIAAkACgALAAwADQAOAA8AEAARABIAEwAUABUAFgAXABgAGQAaABsAHAAdAB4AHwAg
ACEAIgAjACQAJQAmACcAKAApACoAKwAsAC0ALgAvADAAMQAyADMANAA1ADYANwA4ADkAOgA7ADwAPQA+AD8AQABBAEIAQwBEAEUA
RgBHAEgASQBKAEsATABNAE4ATwBQAFEAUgBTAFQAVQBWAFcAWABZAFoAWwBcAF0AXgBfAGAAYQEEAKMAhACFAL0AlgDoAIYAjgCL
AJ0AqQCkAQUAigDaAIMAkwDyAPMAjQEGAIgAwwDeAPEAngCqAPUA9AD2AKIArQDJAMcArgBiAGMAkABkAMsAZQDIAMoAzwDMAM0A
zgDpAGYA0wDQANEArwBnAPAAkQDWANQA1QBoAOsA7QCJAGoAaQBrAG0AbABuAKAAbwBxAHAAcgBzAHUAdAB2AHcA6gB4AHoAeQB7
AH0AfAC4AKEAfwB+AIAAgQDsAO4AugDXALAAsQEHANgA3QDZALIAswC2ALcAxAC0ALUAxQCHAKsAvgC/ALwBCACMAO8BCQROVUxM
AkNSB3VuaTAwQTAHdW5pMDBBRAd1bmkwMEI1B3VuaTAyQkMERXVybwd1bmkyMjE1AAABAAAACgAcABwAAURGTFQACAAEAAAAAP//
AAAAAAAAAAEAAAAKACwALAADREZMVAAYZGV2MgAUZGV2YQAUAAAAAAAEAAAAAP//AAAAAAAA
""",
    "OFL-Poppins.txt": """
Q29weXJpZ2h0IDIwMjAgVGhlIFBvcHBpbnMgUHJvamVjdCBBdXRob3JzIChodHRwczovL2dpdGh1Yi5jb20vaXRmb3VuZHJ5L1Bv
cHBpbnMpCgpUaGlzIEZvbnQgU29mdHdhcmUgaXMgbGljZW5zZWQgdW5kZXIgdGhlIFNJTCBPcGVuIEZvbnQgTGljZW5zZSwgVmVy
c2lvbiAxLjEuClRoaXMgbGljZW5zZSBpcyBjb3BpZWQgYmVsb3csIGFuZCBpcyBhbHNvIGF2YWlsYWJsZSB3aXRoIGEgRkFRIGF0
OgpodHRwOi8vc2NyaXB0cy5zaWwub3JnL09GTAoKCi0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0t
LS0tLS0tLS0tLS0tLS0tClNJTCBPUEVOIEZPTlQgTElDRU5TRSBWZXJzaW9uIDEuMSAtIDI2IEZlYnJ1YXJ5IDIwMDcKLS0tLS0t
LS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0tLS0KClBSRUFNQkxFClRoZSBnb2FscyBv
ZiB0aGUgT3BlbiBGb250IExpY2Vuc2UgKE9GTCkgYXJlIHRvIHN0aW11bGF0ZSB3b3JsZHdpZGUKZGV2ZWxvcG1lbnQgb2YgY29s
bGFib3JhdGl2ZSBmb250IHByb2plY3RzLCB0byBzdXBwb3J0IHRoZSBmb250IGNyZWF0aW9uCmVmZm9ydHMgb2YgYWNhZGVtaWMg
YW5kIGxpbmd1aXN0aWMgY29tbXVuaXRpZXMsIGFuZCB0byBwcm92aWRlIGEgZnJlZSBhbmQKb3BlbiBmcmFtZXdvcmsgaW4gd2hp
Y2ggZm9udHMgbWF5IGJlIHNoYXJlZCBhbmQgaW1wcm92ZWQgaW4gcGFydG5lcnNoaXAKd2l0aCBvdGhlcnMuCgpUaGUgT0ZMIGFs
bG93cyB0aGUgbGljZW5zZWQgZm9udHMgdG8gYmUgdXNlZCwgc3R1ZGllZCwgbW9kaWZpZWQgYW5kCnJlZGlzdHJpYnV0ZWQgZnJl
ZWx5IGFzIGxvbmcgYXMgdGhleSBhcmUgbm90IHNvbGQgYnkgdGhlbXNlbHZlcy4gVGhlCmZvbnRzLCBpbmNsdWRpbmcgYW55IGRl
cml2YXRpdmUgd29ya3MsIGNhbiBiZSBidW5kbGVkLCBlbWJlZGRlZCwKcmVkaXN0cmlidXRlZCBhbmQvb3Igc29sZCB3aXRoIGFu
eSBzb2Z0d2FyZSBwcm92aWRlZCB0aGF0IGFueSByZXNlcnZlZApuYW1lcyBhcmUgbm90IHVzZWQgYnkgZGVyaXZhdGl2ZSB3b3Jr
cy4gVGhlIGZvbnRzIGFuZCBkZXJpdmF0aXZlcywKaG93ZXZlciwgY2Fubm90IGJlIHJlbGVhc2VkIHVuZGVyIGFueSBvdGhlciB0
eXBlIG9mIGxpY2Vuc2UuIFRoZQpyZXF1aXJlbWVudCBmb3IgZm9udHMgdG8gcmVtYWluIHVuZGVyIHRoaXMgbGljZW5zZSBkb2Vz
IG5vdCBhcHBseQp0byBhbnkgZG9jdW1lbnQgY3JlYXRlZCB1c2luZyB0aGUgZm9udHMgb3IgdGhlaXIgZGVyaXZhdGl2ZXMuCgpE
RUZJTklUSU9OUwoiRm9udCBTb2Z0d2FyZSIgcmVmZXJzIHRvIHRoZSBzZXQgb2YgZmlsZXMgcmVsZWFzZWQgYnkgdGhlIENvcHly
aWdodApIb2xkZXIocykgdW5kZXIgdGhpcyBsaWNlbnNlIGFuZCBjbGVhcmx5IG1hcmtlZCBhcyBzdWNoLiBUaGlzIG1heQppbmNs
dWRlIHNvdXJjZSBmaWxlcywgYnVpbGQgc2NyaXB0cyBhbmQgZG9jdW1lbnRhdGlvbi4KCiJSZXNlcnZlZCBGb250IE5hbWUiIHJl
ZmVycyB0byBhbnkgbmFtZXMgc3BlY2lmaWVkIGFzIHN1Y2ggYWZ0ZXIgdGhlCmNvcHlyaWdodCBzdGF0ZW1lbnQocykuCgoiT3Jp
Z2luYWwgVmVyc2lvbiIgcmVmZXJzIHRvIHRoZSBjb2xsZWN0aW9uIG9mIEZvbnQgU29mdHdhcmUgY29tcG9uZW50cyBhcwpkaXN0
cmlidXRlZCBieSB0aGUgQ29weXJpZ2h0IEhvbGRlcihzKS4KCiJNb2RpZmllZCBWZXJzaW9uIiByZWZlcnMgdG8gYW55IGRlcml2
YXRpdmUgbWFkZSBieSBhZGRpbmcgdG8sIGRlbGV0aW5nLApvciBzdWJzdGl0dXRpbmcgLS0gaW4gcGFydCBvciBpbiB3aG9sZSAt
LSBhbnkgb2YgdGhlIGNvbXBvbmVudHMgb2YgdGhlCk9yaWdpbmFsIFZlcnNpb24sIGJ5IGNoYW5naW5nIGZvcm1hdHMgb3IgYnkg
cG9ydGluZyB0aGUgRm9udCBTb2Z0d2FyZSB0byBhCm5ldyBlbnZpcm9ubWVudC4KCiJBdXRob3IiIHJlZmVycyB0byBhbnkgZGVz
aWduZXIsIGVuZ2luZWVyLCBwcm9ncmFtbWVyLCB0ZWNobmljYWwKd3JpdGVyIG9yIG90aGVyIHBlcnNvbiB3aG8gY29udHJpYnV0
ZWQgdG8gdGhlIEZvbnQgU29mdHdhcmUuCgpQRVJNSVNTSU9OICYgQ09ORElUSU9OUwpQZXJtaXNzaW9uIGlzIGhlcmVieSBncmFu
dGVkLCBmcmVlIG9mIGNoYXJnZSwgdG8gYW55IHBlcnNvbiBvYnRhaW5pbmcKYSBjb3B5IG9mIHRoZSBGb250IFNvZnR3YXJlLCB0
byB1c2UsIHN0dWR5LCBjb3B5LCBtZXJnZSwgZW1iZWQsIG1vZGlmeSwKcmVkaXN0cmlidXRlLCBhbmQgc2VsbCBtb2RpZmllZCBh
bmQgdW5tb2RpZmllZCBjb3BpZXMgb2YgdGhlIEZvbnQKU29mdHdhcmUsIHN1YmplY3QgdG8gdGhlIGZvbGxvd2luZyBjb25kaXRp
b25zOgoKMSkgTmVpdGhlciB0aGUgRm9udCBTb2Z0d2FyZSBub3IgYW55IG9mIGl0cyBpbmRpdmlkdWFsIGNvbXBvbmVudHMsCmlu
IE9yaWdpbmFsIG9yIE1vZGlmaWVkIFZlcnNpb25zLCBtYXkgYmUgc29sZCBieSBpdHNlbGYuCgoyKSBPcmlnaW5hbCBvciBNb2Rp
ZmllZCBWZXJzaW9ucyBvZiB0aGUgRm9udCBTb2Z0d2FyZSBtYXkgYmUgYnVuZGxlZCwKcmVkaXN0cmlidXRlZCBhbmQvb3Igc29s
ZCB3aXRoIGFueSBzb2Z0d2FyZSwgcHJvdmlkZWQgdGhhdCBlYWNoIGNvcHkKY29udGFpbnMgdGhlIGFib3ZlIGNvcHlyaWdodCBu
b3RpY2UgYW5kIHRoaXMgbGljZW5zZS4gVGhlc2UgY2FuIGJlCmluY2x1ZGVkIGVpdGhlciBhcyBzdGFuZC1hbG9uZSB0ZXh0IGZp
bGVzLCBodW1hbi1yZWFkYWJsZSBoZWFkZXJzIG9yCmluIHRoZSBhcHByb3ByaWF0ZSBtYWNoaW5lLXJlYWRhYmxlIG1ldGFkYXRh
IGZpZWxkcyB3aXRoaW4gdGV4dCBvcgpiaW5hcnkgZmlsZXMgYXMgbG9uZyBhcyB0aG9zZSBmaWVsZHMgY2FuIGJlIGVhc2lseSB2
aWV3ZWQgYnkgdGhlIHVzZXIuCgozKSBObyBNb2RpZmllZCBWZXJzaW9uIG9mIHRoZSBGb250IFNvZnR3YXJlIG1heSB1c2UgdGhl
IFJlc2VydmVkIEZvbnQKTmFtZShzKSB1bmxlc3MgZXhwbGljaXQgd3JpdHRlbiBwZXJtaXNzaW9uIGlzIGdyYW50ZWQgYnkgdGhl
IGNvcnJlc3BvbmRpbmcKQ29weXJpZ2h0IEhvbGRlci4gVGhpcyByZXN0cmljdGlvbiBvbmx5IGFwcGxpZXMgdG8gdGhlIHByaW1h
cnkgZm9udCBuYW1lIGFzCnByZXNlbnRlZCB0byB0aGUgdXNlcnMuCgo0KSBUaGUgbmFtZShzKSBvZiB0aGUgQ29weXJpZ2h0IEhv
bGRlcihzKSBvciB0aGUgQXV0aG9yKHMpIG9mIHRoZSBGb250ClNvZnR3YXJlIHNoYWxsIG5vdCBiZSB1c2VkIHRvIHByb21vdGUs
IGVuZG9yc2Ugb3IgYWR2ZXJ0aXNlIGFueQpNb2RpZmllZCBWZXJzaW9uLCBleGNlcHQgdG8gYWNrbm93bGVkZ2UgdGhlIGNvbnRy
aWJ1dGlvbihzKSBvZiB0aGUKQ29weXJpZ2h0IEhvbGRlcihzKSBhbmQgdGhlIEF1dGhvcihzKSBvciB3aXRoIHRoZWlyIGV4cGxp
Y2l0IHdyaXR0ZW4KcGVybWlzc2lvbi4KCjUpIFRoZSBGb250IFNvZnR3YXJlLCBtb2RpZmllZCBvciB1bm1vZGlmaWVkLCBpbiBw
YXJ0IG9yIGluIHdob2xlLAptdXN0IGJlIGRpc3RyaWJ1dGVkIGVudGlyZWx5IHVuZGVyIHRoaXMgbGljZW5zZSwgYW5kIG11c3Qg
bm90IGJlCmRpc3RyaWJ1dGVkIHVuZGVyIGFueSBvdGhlciBsaWNlbnNlLiBUaGUgcmVxdWlyZW1lbnQgZm9yIGZvbnRzIHRvCnJl
bWFpbiB1bmRlciB0aGlzIGxpY2Vuc2UgZG9lcyBub3QgYXBwbHkgdG8gYW55IGRvY3VtZW50IGNyZWF0ZWQKdXNpbmcgdGhlIEZv
bnQgU29mdHdhcmUuCgpURVJNSU5BVElPTgpUaGlzIGxpY2Vuc2UgYmVjb21lcyBudWxsIGFuZCB2b2lkIGlmIGFueSBvZiB0aGUg
YWJvdmUgY29uZGl0aW9ucyBhcmUKbm90IG1ldC4KCkRJU0NMQUlNRVIKVEhFIEZPTlQgU09GVFdBUkUgSVMgUFJPVklERUQgIkFT
IElTIiwgV0lUSE9VVCBXQVJSQU5UWSBPRiBBTlkgS0lORCwKRVhQUkVTUyBPUiBJTVBMSUVELCBJTkNMVURJTkcgQlVUIE5PVCBM
SU1JVEVEIFRPIEFOWSBXQVJSQU5USUVTIE9GCk1FUkNIQU5UQUJJTElUWSwgRklUTkVTUyBGT1IgQSBQQVJUSUNVTEFSIFBVUlBP
U0UgQU5EIE5PTklORlJJTkdFTUVOVApPRiBDT1BZUklHSFQsIFBBVEVOVCwgVFJBREVNQVJLLCBPUiBPVEhFUiBSSUdIVC4gSU4g
Tk8gRVZFTlQgU0hBTEwgVEhFCkNPUFlSSUdIVCBIT0xERVIgQkUgTElBQkxFIEZPUiBBTlkgQ0xBSU0sIERBTUFHRVMgT1IgT1RI
RVIgTElBQklMSVRZLApJTkNMVURJTkcgQU5ZIEdFTkVSQUwsIFNQRUNJQUwsIElORElSRUNULCBJTkNJREVOVEFMLCBPUiBDT05T
RVFVRU5USUFMCkRBTUFHRVMsIFdIRVRIRVIgSU4gQU4gQUNUSU9OIE9GIENPTlRSQUNULCBUT1JUIE9SIE9USEVSV0lTRSwgQVJJ
U0lORwpGUk9NLCBPVVQgT0YgVEhFIFVTRSBPUiBJTkFCSUxJVFkgVE8gVVNFIFRIRSBGT05UIFNPRlRXQVJFIE9SIEZST00KT1RI
RVIgREVBTElOR1MgSU4gVEhFIEZPTlQgU09GVFdBUkUuCg==
""",
}


# ==== INICIO TRASLADOS ====
# Lista de traslados de círculo registral (JSON comprimido con zlib, en base64).
# Se regenera con: python desarrollo/generar_traslados.py <carpeta con los archivos de traslados>
TRASLADOS_COMPRIMIDO = """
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
F57sJbwLT/om78KTr7p34dyHIL0LT77q3oUnX3XvwpOvunfhyVfdu/CkDfEuvDh+9S6cOz2kd+Hc6SG9C+dOD+ldeDGV9i68mA97
F17Mh70LL+bD3oVz94P0Lpy7H5R34VzDXd6Fcw13eRfeGHCXd+G9ecGaJp4TWt6F85zQ8i68sRVqeRfeWCdZ3oV38F7Hh+JevQtv
LLEs78J5Jmp5F97Iwsu78MZXvbwLb3zVy7twHuJa3oXzENfyLpwnsZZ34TyJtbwL50ms5V04T2It78Ib86/lXXhj/rW8C+fa/PIu
vJsX7GlqXrCnCdlaeRfeyNbKu/BGylXehXMLg/IunFsYlHfh3MKgvAvnFgblXTj3ISjvwrkPQXkXzn0IyrvwwWRbeRc+mGwr78Ln
IxLjQ4GEd+GDybbyLnww2VbehQ8m28q7cJ7XXN6F87zm8i6c5zWXd+GDYUN5Fz6Lz9XTtNjCniZMQJV34cN82LvwwQRUeRc+TKW9
Cx9MQJV34YMJqPIunFuOlHfhPEy7vAvnYdrlXTgP0y7vwnmYdnkXzsO0y7vwwfRIeRc+mG0o78IH1ejlXfigGr28Cx/Yy/IufC4f
jqfp8uF4mi4fjqcJm0SUd+HDUbN34TxfvbwLH/jh8i6cR7OXd+GTvFdPE8d03oVzi6DyLnyKzeRp4nDQu/DhcNC78EElb3kXPhwi
eRc+HOd4Fz4c53gXPrDS5V34cIjkXfhwiORd+HCI5F34cIjkXfhwiKRd+POcaCbtwl8omkm78BeKZtIu/IWimbQLf6FspvCheHO0
Cy9uOFXahRc3nCrtwp9JZjOND/1tpv48TZhE7c/ThGytP08TsrX+PE2H9+ppOrxXTxMqUvrzNCFH7M/ThByxP0/T5QV7mqCWe3ma
ME3dy9OEaepeniYI7V6epuKvepqKv+ppgqnt5WmCqe3lacJyl16eJix36eVpwnKX3p4mLHfp7WnCcpfeniYI7d6eJpQf9PY0IdHr
7WmCC+/taUKO2NvThByxt6cJOWJvTxP8cB9PE/xwH08T/HBrF/7mEXGv2oW/UCChXfgLZTNpmri3XGsXXtxbrrULL24Q19qFFzeI
a+3CixvEtXbhxQ3iWrvw4gZxfT1NsJd9PU2wl309TbCXfT1NKJ/v62lCPtzX08R8+HqamA9fTxOKCjs8TZC8HZ4mlM93eJrghzs8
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
k/duTxNq8t7taYINudvThIXFuz1N2P59t6cJNXnv9jShqsXdnibIwLs9TZCBd3uaAjRtTxNype/xNGGnzD2eJiQC3ONpwk6Z6134
hdK43oVfKI3rXfjFTpnrXfjFTpnrXfjFTpnrXfjFTpnrXfiFgrzehV8oyOtd+E3Q5F34TdDkXfiFqrrehV/sMrjehV/sMrjehV/s
MrjehePk5LzehePk5LzehV9sPLnehV8UibjehV8I7etd+EX6wfUunIWwr3fhF+kH17vwC2d6vQu/cKbXu3CciJ3Xu/CLfMTrXfiF
qb3ehV+Y2utd+EW+xPUu/CJf4noXfpEvcb0Lv8iXuN6F47jyvN6FM/X4ehfO1OPrXTjTca934UzHvd6Fs3L39S6c5bevd+HBj6R3
4cnZlXfhydmVd+HJ2ZV34UxRvd6FJ2dX3oUnZ1fehSdnV96FJ5HwLpzFoa934SwOfb0LT4LoXXhytOZdeHK05l14crTmXXhytOZd
eHK05l14crTmXXhytOZdeHK05l14crTmXXhytOZdeHK05l14crTmXXhytOZdeHK05l14crTmXXhitBbehSdGa+FdeGK0Ft6FJ0Zr
4V04C9eHd+EsXB/ehbNwfXgXzsL14V04C9eHd+EsXB/ehbNwfXgXzsL14V04C9eHd+EsXB/ehbNwfXgXzsL14V04C9eHd+EsXB/e
hXN/TngXzv054V04C9eHd+EsXB/ehbNwfXgXzsL14V04C9eHd+EsXB/ehbP6fHgXzurz4V04q8+Hd+GsPh/ehbP6fHgXzurz4V04
q8+Hd+GsPh/ehbP6fHgXzurz4V04q8+Hd+HcihfehXMrXngXXkg/CO/CC+kH4V04NwCGd+Eslx/ehbNcfngXXkg/CO/CC+kH4V14
If0gvAsvpB+Ed+GF9IPwLryQfhDehRfSD8K78EL6QXgXzmMQwrtwHoMQ3oXzGITwLpzHIIR34TwGIbwL567b8C6cu27Du/C6vFdP
ExbHw7twHvkQ3oXzyIfwLpxHPoR34YXF8fAuvLA4Ht6FFxbHw7vwwuJ4eBdeWBwP78ILi+PhXTgP1QjvwnmoRngXzkM1wrvwwuJ4
eBfeNATehQ/HiN6FD2nyLnxIk3fhQ5q8C5//NNP4UPyqd+HcJhzehXObcGgXPiwPGtqFz+JcXbvwYWXR0C58WFk0tAsf1r0M7cKH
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
XUHbu/Chg/EufLBksL0LH46HvQsfyPvtXfgsPpzyoWwmTdNwru5dOHcFbe/Ch59m78K5K2h7Fz7Urd6FDxnWLvx8ZFi78PORYe3C
z/fxgkuHUlVpF364yWZrF364U+ZoF364U+ZoF364Z+VoF34+5IUf7cLPhxXu83maMJY4n6cJH8nzeZqa9+ppGt6rp2mIhKaJibFH
u/DDxNijXfhhYuzRLvxs7M0/2oUf5tQe7cIPsyCPduFnE0Ttws9ONlP5UDZT+1A2k6cJ4+GzPU2Y5p/tacI0/2xPE6b5R7vwwzzT
o134wWmHdbQLf/mTQEK78IOz+OpoF35wFl8d7cIP0/uOduHn8lXXLvyF4oK1Cz8XG+yPduEvQ5UXfHwomkm78Jfcyl/VNN3mr6YP
xZujXfhBGckX2j6UFzw+FJ9m7cIPM42OduEH55jV0S78hQJE7cIPM42OduGHmUZHu/DXv/CC04eC4etpgm8619OEbPRzPU0oTXHC
04SsqhOeJkwbTniaII1OeJowfz3haWLfFJ4m+OETnib44ROepuJz9TQVH46nCZL3pKcJuzNPeprgh096mmAITnqasDvzpKcJuzOP
duEn+c3RLvyF4n3VLvyFAgntwl8okdA0JdLnj3bhLxQXrF34C8UFaxd+mAZ2tAs/TKE52oUfptCc8jQhz/SUp+nygj1NnJiVp4mz
q/I0cXbVnibOrtrThOWR054mfuna08QvXXuaYGpPe5r4kWxPEz+S7WniR7I9TfzmaBd+WJXxaBf+uiI8HO3CXyh/dftQPBztwg8r
FR7vwgubp4534cXe37vwYu/vXXix9/cuvDhZ8S6cWVXXu3BmVV3vwgufq+tdOBOyrnfhTMi63oXXYainCR/J6114XT4cT9Plw/E0
XbawpwkLFde78MJCxfUuvKGqrnfhjWWv6114Y2R6vQvvj82kacJBiXW9C+/FX9U0NV9178Kbr7p34c1X3btwln293oV381c9TUjH
vd6FNzzi9S6cGSnXu3BmpFzvwpmRcr0LZ1rJ9S582K15Fz7s1rwLHyzdXu/CB1b6ehc+fK7eheMUyxdqabofBwTahd+PvYR24fdj
L6Fd+P34Vdcu/H7BZhofil/VLvx+mKxc7cLvB0F2tQu/H2YcV7vw+7FH1C78LmSjX+3C7+Kbo134XZfNpGlawWZqH4o3R7vwy0qF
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
2ibvwoNtk3fhwXGOd+HBcY534cFxjnfhwXGOd+HBcY534YHC2OVd+O+1vj9RT9MFEt6FB3sw3oUnXzrvwpMvnXfhyTfHu/Dkm+Nd
eP71XMdHf4O4vQtPfF+3d+EZ/KvbRwPR46OJqKepecGepuYFe5qaF+xpwvd1exeeGJht78ITA7PtXXhiYLa9C6/F6PbRhejx0Y3o
9VG8Od6F1wKI3oUXiru3d+GFUovtXXgtgOhdeKGjt70LLxR4bO/CCwUe27vwQoHH9i68UOCxvQsvdGq3d+GFTu32Lrzwfd3ehRe+
r9u78Dq8TZ4m9Na2d+GFLtf2Lrwwsbi9Cy9U32zvwgvVN9u78Lq8YE9T4M3xLrwwE7q9Cy8Ygu1deGGebnsXXljbsL0LL8j77V14
Qd5v78KLPRjvwos9GO/Ciz0Y78KLPRjvwos9GO/Caxj1NMGZbu/CG9OZ27vwhjPd3oX34V/dPgr8vQtvNuHehTebcO/Cm42pd+Fc
nbm9C2+Oc7wLb45zvAtvVGls78IbRQ/bu/BmY+pdeEO3bu/Cm+2wd+HNdti78GY77F14Fx+Op4lNuHfhzSbcu/DGBNT2Lryhb7Z3
4c122LvwYWPqXThXGG/vwrl0dnsXPmybvAsfdvS8C5/L29Q+ijfHu/CBqtrehQ/bYe/CB6vkt3fhg0KA7V34oKpqexc+zdvkaWK/
ybtwrljc3oUPZri3d+Ez/K2WpvnY99cufD7aS+3C5+NXXbvw+fhV1y58PtpL7cLnwzLhrV34fM07nD7KO1w6ShC1Cx+ugNrahc+C
qjrahQ8XFB3twoeLbI524bOAxNEufFbwr2qaVjGqaVpA4mgXPlwpc7QLH66UOdqFD1fKnM/ThHb4LE8Txq9neZpg4I924bPR+Tna
hc/GIPRoFz4by4SPduGzodGPduGzF39r+Sh/q6Zpbz4cTRPXcRztwuf3WUE/UU0TK7SPduFzsPfN0S58Dva+OdqFDyu0j3bhwyLg
o13420mGD6d8lA+nfXQjOj6KN0e78BcF/tqFD8txz/E0YRB6jqcJI8lzPE3EX7vwN7gCEtqFvyh/q6bpshuiXfgb0vGCx0fBsHbh
LwqGtQt/UTCsXfiLovXXLvxFgb924S+K53o9TajlOtfTdHiHPU2Hd9jTdHibPE38XIWnCSsqTniaYC9PeJpgL094moZRTxNGzUe7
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
8GKVRmgXXtyHILQLr4+vunbh9fFV1y68Pn6atQuvDytlQrvw4kbYoV14cf41tAsvzr+GduHFPRdCu/Bam89V07T4zdEuvBY7BNqF
FzeJCO3Ci3suhHbhtfnSaRdem2M67cKLU3yhXXhxii+0C6/N4aB24cXZwdAuvDg7GNqF1+ZwULvw4o4AoV140Q+HduF1DqOaJnrE
0C68uMI4tAsvrjAO7cKLOwGHduHFnYBDu/Di9qChXXgFP83ahVcQCe3CKzhs0C68YvOCNU1c6xvahRd32wztwou7bYZ24cXdNkO7
8OKWmdGepuRt8jSx3zSeJo5zxtPEcc54mrBxfYyniSOO8TRB3od24fWXqdUuvP4ytdqF11+mVrvw+ktBahf+NqD83fqnduEv2ohq
mrgSNbULLy7sTO3CKwFiahf+ovyrniYMffPzNGH+NbULLy7FS+3Ci0vxUrvw4ravqV34i4Im7cJfdBDVNNVmVNNEVZXahRf1TWoX
XtQ3qV14Ud+kduFFfZPahRe3zEztwosr21K78BfFm6Nd+IviuWoXXjzFMrenCfI+t6dp+Fs9TcPf6mka/lZN03x8ru2j/K3jo/jS
aRf+omhMtQuvOfyrlqbmyrbULry5jCm1C2+uRUrtwptLe1K78ObSntQuvLm0J7ULby7tSe3Ce/F91S68FyqNUrvwXlCQqV14b9Kk
XXjTN6V24U1plNqFNzd0TO3Cmxs6pnbhvbFUILUL732JxPgokNAuvDeqqlK78KaqSu3C+/Cl0y68T/KCr4/ygsNH8eHQLrwPO3ra
hfcp/tb2Ubw52oX3YQ9Gu/Bm7WVqF96svcz0NLFFTE8Tdj5L7cL7frxN4aO8TemjvE2apsuPpHbhzZPiUrvw5klxqV1486S41C68
eVJcahfe9MOpXXjTD2d5mmAvszxNxb/qaWIvXLvw5r6XqV14c9/L1C68A8VnqV14B4rPUrvwDoKoXXjz5KnULryD41ftwpt7kKV2
4Z1/XbCmKf+64PJR3uH2UT7X8VF8OLQLf3U7+Kvahb8o/6qmiXuQpXbhzT3IUrvw5hlQqV34c0Zoh7ULf1GAqF34iwJ/7cJflM91
fPT3cy3twp8fC0SXjyai20cL0eOjjej1Ud4mTVNjmrq0C3/RhWj56Ea0fZTPdXwUz3V5mvCRrOVpwkeylqcJFdq1PE3BqKcJw8Fa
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
PPHhuN6FJxTk9S488c253oUnvjnXu/DEN+d6F44Df871LjzxzbnehSfqTK934YnP1fUuPPG5ut6FJ+pMr3fhiS/d9S488aW73oVz
e9DrXXiizvR6F86dRa934dxZ9HoXzp1Fr3fh3Fn0eheeqDO93oUn6kyvd+GJOtPrXXiizvR6F56oM73ehSfqTK934YmleNe78MRS
vOtdeKK69XoXnqhuvd6FJ6pbr3fhierW6114orr1eheeqG693oUnpr2ud+GJ6tbrXXiiuvV6F54oFr3ehSeKRa934Yl5uutdeGKe
7noXnpinu96FJ+bprnfhiXm66114Yp7ueheemKe73oUn5umud+GJybbrXXhisu16F56YbLvehScm26534YnJtutdeGKy7XoXnphs
u96FJybbrnfhicm26114YrLteheeKFG93oUn5umud+GJebrrXXhinu56F56Yp7vehSfm6a534Yl5uutdeKJE9XoXnpjiu96FJ6b4
rnfhiSm+6114YorvehdemOK73oUXpviud+GFKb7rXXhhiu96F16Y4rvehRem+K534YUpvutdeGGK73oXXpjiu96FF6b4rnfhhSm+
6114YYrvehdemOK73oUXpviud+EFP3y9Cy/44etdeMEPX+/Ca/M2eZogPq934UXx6V14UXx6F14Un96FF8Wnd+FF8eldeFF8ehde
FJ/ehRfFp3fhRfHpXXhBfIZ34QXxGd6FF8RneBdeEJ/hXXhBfIZ34QXxGd6FF8RneBdeEJ/hXXhBfIZ34QXxGd6FF8RneBdeEJ/h
XXhBfIZ34QXxGd6FF8RneBdeEJ/hXXhBfIZ34QXxGd6FF8RneBdeEJ/hXXhBfIZ34QXxGd6FF8RneBdeEJ/hXXhBfIZ34QXxGd6F
F8RneBfOE8XCu/CC+AzvwgviM7wL5zlm4V04zzEL78ILCxTCu/DCsv7wLrxgasO78IKpDe/CC6Y2vAsvmNrwLrxgasO7cB4yF96F
F0xteBfO8+nCu3CeTxfehfN8uvAuvLCiIrwLL0je8C68IHnDu/CC5A3vwguSN7wLL0je8C68IHnDu/CC5A3vwguSN7wL74/R46MA
0bvwXoyGj4Jh78IbBVnhXXijICusC/9Zd8LfKml6507BhoR14e/cGgxCw7rwd/wAP5LWhb/N8fnhsC78Rdn6Wxf+Nsfn99W68Lfr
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
2zY5HOi2TQ4HutaQiwNda8jFga415OJA1xpycaBrDbmw2D6tIfMhe1pD5kP2tIZcWBSa1pALK7vSGjJ3YUhryAVdSWvIRV2xhlx4
qpvWkLl0Ia0hFz3HGnLRc6whF9avpjXkAsymNeQCzKY15MJzq7SGXFhMmNaQuZIkrSEXFhOmNeTCYsK0hlxYoJXWkAurENMaMpsn
pDVkNk9Ia8iFN/XSGnLhTb20hlx4czatIRfenE1ryIU3Z9MacmGhXVlDLiy0K2vIhYV2ZQ25sdCurCE3esyWNeSGWpc1ZC4JK2vI
jUczZQ258WimrCFzEVpZQ+YitLKG3FhOXNaQ2QWlrCGzC0pZQ2YXlLKG3Fi6UNaQG2/qlTXkxpqHsobceFBS1pAbPWbLGnKjx2xZ
Q26831HWkBvvd5Q1ZHazKWvI7GZT1pDZzaasITcMuawhNwy5rCE3DLmsITcMuawhNwy5rCE3DLmsITcMuawhNwy5rCGze39ZQ+bi
3rKGzMW9ZQ2Zi3vLGjIX95Y15IYhlzXkhiGXNeSGIZc15IYhlzXkhiGXNeSGIZc15G5+R5uc5ne0yXn8jjY5j9/RJgfyUNaQuSy8
rCFzWXhZQ+ay8LKG3ACEsobccICyhtxwgLKG3HCAsobccICyhsw9LssaMjeOLGvI3DiyrCFz48iyhvw4srKG/Diysob8OLKyhsw9
LssaMl8oKGvIfKGgrCE/jqysIT/eWK0hP95YrSE/XletIbPbW1lDZiOssobMHQrKGjJ3KChryNyhoKwhsyV+WUNmn/myhsw+82UN
mX3myxoym32VNWS2NS5ryGxrXNaQ2da4rCEPQ24NeTh4sIY8eGxR1pDZQq2sIbOFWllDXiqZNeSlkllDXiqZNeQlBFlDXo4BrCEv
Icga8vKmYw15edOxhrx45F3WkNnQrKwhs6FZW0NmQ7O2hswuYW0NmV3C2hoyu4S1NWR2CWtryIsrQFtD3sfTYZOzPB0uOd/mbzw4
awvxHaUhf5u/4TtKQ/42f8NHlYb8FeI8SkP+Cvkd0xYuCksW4grQ0pCHr4a1NOThq2F9bHKaR9UmBxervjY5vFhdmxxerK5NDkZW
fW1ylh/VJoc/5GuTs/yoNjl4GtjXJgdPA1sa8hw8DWxpyHPwwKulIc/BA6+WhjxsMNjSkIcNBlsa8vBtxJaGPHwbsaUhD99GbGnI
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
bywFNyh4LAU3KHgsBXPfwLEU3KDgsRTcoOCxFNyg4LEU3KDgsRTcoOCxFMxNFcdSMDdVXEvB3FRxLQU3KHgtBTcoeC0FNyh4LQU3
KHgtBXPjyLUU3KDgtRTcoOC1FNyg4LUU3KDgtRTcoOC1FNyg4LUU3KDgtRTcoOC1FMwNQNcuJ+YGoGsNuWHIaw25YchrDblhyGsN
uWHIaw25YchrDblhyGsNuWHIaw2Z+7GuNeSGIa815IYhrzVk7gC71pAbhrzWkBuGvNaQG4a81pC5We1aQ+ZmtWsNuWHIaw25Ychr
DZnb4641ZG6Pu9aQuT3uWkNuGPJaQ24Y8lpDbhjyWkNuGPJaQ+YWwGsNmVsArzXkhiGvNeSGIa81ZG46vNaQG4a81pAbhrzWkBuG
vNaQG4a81pAbhrzWkLkj81pD5o7Maw25YchrDZlbOa81ZG7lvNaQG4a81pAbhrzWkLl59FpDbhjyWkNuGPJaQ24Y8lpDbhjyWkPm
BtlrDZkbZK815IYhrzXkhiGvNWRuyb3WkBuGvNaQG4a81pC5CfhaQ24Y8lpDbhjyWkNuGPJaQ24Y8lpD5kbnaw35wZDXGvKDIa81
5AdDXmvID4a81pAfDHmtIT8Y8lpDfjDktYb8YMhrDfnBkNca8oMhrzXkB0Nea8gPhrzWkB8Mea0hPxjyWkN+MOS1hvxgyGsN+cGQ
1xrygyGvNeQHQ15ryA+GvNaQHwx5rSE/GPJaQ34w5LWG/P4a8tfcxibnryF/hTY5fw353x57srBRaJPz15C/Qpucv4b8b3M+Wbgo
tMn5a8hfoU3OX0P+Cm1y/hryV2iTE0iONeQXSI415BdIjjXkF0iONeQXSI415BdIjjXkF0iONeSXSI415JdIjjXkl0iONeSXSI41
5JdIjjXkl0iONeSXSI415JdIjjXkl0iONeSXSI415FdIjjXkV0iONeRXSI415FdIjjXkV0iONeRXCIA15Fc4HdaQX+N0WEN+jdNh
Dfk1Toc15Nc8HTY5zdNhk9P4IVtDfo3zaA35NX7I1pBf44dsDfk1kmMN+T0kxxrye0iONeT3kBxryO8hOdaQ30NyrCG/h+RYQ34P
ybGG/B6SYw35PSTHGvJ7SI415DdIjjXkN0iONeQ3SI415DdIjjXkN0iONeQ3SI415DdIjjXkN0iONeQ3SI415DdIjjXkt0iONeS3
SI415LdIjjXkt0iONeS3SI415LdIjjXkt0iONeS3SI415LdIjjXkt0iONeT5ITnWkOeH5FhDnh+SYw15fkiONeT5ITnWkOeH5FhD
nh+SYw15fkiONeT5ITnWkOeH5FhDnoPkWEOeg+RYQ56D5FhDnoPkWEOeg+RYQ56D5FhDnoPkWEOeg+RYQ56D5FhDnoPkWEOei+RY
Q56L5FhDnovkWEMewqw15CHMWkMewqw15AHMHmvIA5g91pAHMHusIQ9g9lhDHsDssYY8gNljDXkAs8ca8gBmjzXkAcwea8gDmD3W
kAcwe6whD2D2WEMewOyxhjyA2WMNeQCzxxryAGaPNeQBzB5ryAOYPdaQBzB7rCEPYPZYQx7A7LGGPIDZYw15ALPHGvIAZo815AHM
HmvIA5g91pAHMHusIQ9g9lhDHsDssYY8heRYQx6I7rGGPIXkWEOeQnKsIQ8M+VhDHhjysYY8MORjDXlgyMca8sCQjzXkgSEfa8gD
Qz7WkAeGfKwhDwz5WEMeGPKxhjyg4GMNeUDBxxrygIKPNeQBBR9ryAMKPtaQBxR8rCHPYwBsckDBxxrygIKPNeQBBR9ryAMKPtaQ
BxR8rCEPKPhYQx5Q8LGGPKDgYw15QMHHGvKAgo815AEFH2vIAwo+1pAHFHysIQ8o+FhDHlDwsYY8oOBjDXlAwcca8oCCjzXkAQUf
a8gDCj7WkAcUfKwhDyj4WENeiO6xhrwQ3WMNeSG6xxryQnSPNeSF6B5ryAvRPdaQF6J7rCHvj+dxbSGuANaQFzB7rCEvYPZYQ17A
7LGGvIDZYw15AbPHGvICZo815AXMHmvIC5g91pAXMHusIS9g9lhDXsDssYa8gNljDXkBs8ca8gJmjzXkJSFaQ14SojXkJSFaQ14S
ojXkJSFaQ14Q4rWGvCDEaw15QYjXGvKCEK815AUhXmvIC0K81pAXhHitIS8I8VpDXhDitYa8IMRrDXlBiNca8oIQrzXkBSFea8gL
QrzWkBeEeK0hLwjxWkNeEOK1hrwgxGsNeUGI1xryghCvNeQFIV5ryAtCvNaQF4R4rSEvCPFaQ14Q4rWGvCDEaw15QYjXGvKCEK81
5AUhXmvIC0K81pAXhHitIS8I8VpDXhDitYa8IMRrDXmxDPVaQ17Y47WGvLDHaw15YY/XGvLCHq815IU9XmvIC3u81pAX9nitIS/s
8VpDXtjjtYa8sMdrDXlhj9ca8sIerzXkhT1ea8gLe7zWkBf2eK0hL+zxWkNe2OO1hrywx2sNeWGP1xrywh6vNeSFPV5ryAt7vNaQ
F/Z4rSEv7PFaQ17Y47WGvLDHaw15YY/XGvLCHq815IU9XmvIi2WoVxpy/YCWVxpy/YCWVxpy/YCWVxpy/YCWVxpy/YCWVxpy/YCW
Vxpy/YCWVxpy/bAM9UpDrh+080pDrh+08z6bHGjnfTY50M77bHKgnffZ5EA777PJgXbeZ5MD7bxjkwPtvGOTA+28Y5MD7bxjkwPt
vGOTA+28Y5MD7bxjkwPtvGOTA+28Y5ODZah3bHKwDPWuTQ6Wod61ycEy1Ls2OViGetcmB8tQ79rkwJDv2uTAkO/a5MCQ79rkwJDv
2uTAkO/a5MCQ42eTA0OOn00ODDl+Njkw5PjZ5MCQ42eTA0OOn00ODDl+Njkw5PjZ5MCQ42eTA0OOn00ODDmOTQ4MOY5NDgw5jk0O
DDmOTQ4MOY5NDgw5jk0ODDmOTQ4MOY5NDgw5jk0ODDmOTQ4MOa5NDgw5rk0ODDmuTQ4MOa5NDgw5rk0ODDmuTQ4MOa5NDgw5rk0O
DDmuTQ4MOa5NDgw5wiYHhhxhkwNDjrDJgSFH2OTAkCNscmDIETY5MOQImxwYcoRNDig4wibnMQA2OaDgSJscUHCkTQ4oONImBxQc
aZMDCo60yQEFR9rkgIIjbXJAwZE2OaDgSJscUHCkTQ4oOMomBxQcZZMDCo6yyQEFR9nkgIKjbHJAwVE2OaDgKJscUHCUTQ4oOMom
BxQcZZMDCo62yQEFR9vkgIKjbXJAwSENuQ4oOKwhH1BwWEM+oOCwhnxAwWEN+YCCwxryAQWHNeQDCg5ryAcUHNaQDyg4rCEfUHBY
Qz6g4LCGfEDBYQ35gILDGvIBBYc15AMKDmvIBxQc1pAPKDisIR9QcFhDPqDgsIZ8QMFhDfmAgsMa8gEFhzXkAwoOa8gHMBvWkM/l
ebTJuTyPNjmA2bCGfACzYQ35AGbDGvIBzIY15AOYDWvIBzAb1pAPYDasIR/CrDXkQ5i1hnzoq9aQD3w1rSEf+GpaQz7w1bSGfOCr
aQ35wFfTGvKBr6Y15ANfTWvIB76a1pAPfDWtIR/4alpDPvDVtIZ84KtpDfnAV9Ma8oGvpjXkA19Na8gHvprWkA98Na0hH/hqWkM+
8NW0hnzgq2kN+cBX0xryga+mNeQDX01ryAe+mtaQD3w1rSEf+GpaQz7w1bSGfOCraQ35wFfTGvKBr6Y15ANfTWvIB76a1pAPfDWt
IR/4alpDPlijm9aQD2A2rSEfwGxaQz6A2bSGfACzaQ35AGbTGvIBzKY15AOYTWvIBzCb1pAPYDatIR/AbFpDPoDZtIZ8ALNpDfkA
ZtMa8gHMpjXkA5hNa8gHMJvWkA9gNq0hH8BsWkM+gNm0hnwAs2kN+QBm0xryAcymNeQDmE1ryAcwm9aQD2A2rSEfwGxaQ76A2bSG
fAGzaQ35AmbTGvIFzKY15AuYTWvIFzCb1pAvYDatIV/AbFpDvoDZtIZ8AbNpDfkCZtMa8gXMpjXkC5hNa8gXMJvWkC9gNq0hX8Bs
WkO+gNm0hnwBs2kN+QJm0xryBcymNeQLmE1ryBcwm9aQL2A2rSFfrNFNa8gXa3TTGvIFBac15AsKTmvIFxSc1pAvKDitIV9QcFpD
vqDgtIZ8QcFpDfmCgtMa8gUFpzXkCwpOa8gXFJzWkC8oOK0hX6zRTWvIF4ac1pAvDLmsIV8YcllDvjDksoZ8YchlDfnCkMsa8oUh
lzXkC0Mua8gXhlzWkC8MuawhXxhyWUO+MOSyhnxBwWUN+YKCyxryBQWXNeQLCi5ryBcUXNaQLyi4rCFfiG5ZQ77N02GT0zwdNjnw
1bKGfOGrZQ35wlfLGvKFr5Y15AtfLWvIF75a1pAvfLWsIV/4allDvvDVsoZ8h0fVJgeCVNaQLwSprCFfCFJZQ74QpLKGfCFIZQ35
QpDKGvKFIJU15AtBKmvId3kebXKW59EmB55T1pADnlPWkAOeU9aQA55T1pADSFLWkANIUtaQA0hS1pDjx9MhkxOHR3VsIY/q2kL8
OqwhB6yjrCEHrKOsIQeso6whB6yjrCEHrKOsIQeso6whB6yjrCEHrKOsIQeso6whB6yjrCEHrKOsIQeso6whB6yjrCEHrKOsIQes
o6whB6yjrCEHrKOsIQeso6whB6yjrCEHrKOsIQeso6whB6yjrCEHrKOsIQeso6whB6yjrCEHrcMactA6rCEHrcMactA6rCEHrcMa
ctA6rCEHrcMactA6rCEHrcMactA6rCEHrcMacmC9XFlDDiKJNeQgklhDDiKJNeQgklhDDiKJNeQgklhDDqyXK2vIQV2xhhxYL1fW
kAPr5coactBzrCEHPccacsBz2hpywHPaGnLAc9oacsBz2hpywHPaGnLAc9oacsBz2hpywHPaGnLAc9oacmC9XFtDDqyXa2vIgfVy
bQ05sF6urSEH1su1NeTAerm2hhxY9tbWkAPL3toacmDZW1tDDix7a2vIMQyATQ6WvbU15MCyt7aGHEDLtoYcQMu2hhxAy7aGHEDL
toYcQMu2hhxAy7aGHEDLtoYcQMu2hhxAy7aGHFj21taQA8ve2hpygEnbGnKASdsacoBJ2xpygknbGnKCSdsacoJJ2xpyYtlbW0NO
LHtra8iJZW9tDTkhum0NOSG6bQ05IbptDTkhum0NObHsra0hJyi4rSEnKLitIScouK0hJyi4rSEnKLitIScouK0hJyi4rSEnKLit
IScouK0hJyi4rSEnKLitIScouK0hJyi4rSEnKLitIScouK0hJyi4rSEnKLitIScouK0hJyi4rSEnKLitIScouK0hJyi4rSEnKLit
IScouK0hJyi4rSEnKLitIScouK0hJyi4rSEnKLitIScouK0hJyi4rSEnKLitIScouK0hJyi4rSEnKLitIScouK0hJyi4rSEnKLit
IScouK0hJyi4rSEnKLitIScouK0hJyi4rSEnKLitIScouK0hJ63DGnLSOqwhJ63DGnLSOqwhJ63DGnLSOqwhJ63DGnLSOqwhJ6zj
WUNOWMezhpywjmcNOWEdzxpywjqeNeSEdTxryAnreNaQE9bxrCEnrONZQ05Yx7OGnLCOZw05YR3PGnLBOp415IJ1PGvIBet41pAL
1vGsIRes41lDLljHs4ZcsI5nDblgHc8acsE6njXkgnU8a8gF63jWkAvW8awhF6zjWUMuWMezhlywjmcNuSAPzxpyHZ5Hm5zD82iT
A3l41pAL8vCsIRfk4VlDLsjDs4ZckIdnDbkgD88ackEenjXkAiA8a8gFQHjWkCsYAJscAMKzhlwAhGcNuQAIzxpyARCeNeQCIDxr
yAVAeNaQC4DwrCEXAOFZQy4AwrOGXACEZw25AAjPGnIBEJ415AIgPGvIBUB41pALgPCsIRcA4VlDLgDCs4ZcxUKbHCwletaQC0uJ
njXkwlKiZw25sJToWUMuLCV61pALS4meNeTCUqJnDbmwlOhZQy4sJXrWkAtLiZ415MJSomcNubCU6FlDLiwletaQC0uJnjXkwlKi
Zw25sJToWUMuLCV61pALS4meNeTCUqJnDbmwlOhZQy603nrWkAtrkJ415ILLPWvIBZd71pALLvesIRdc7llDLrjcs4ZccLlnDbng
cs8acsHlnjXkostZQy66nDXkostZQy66nDXkostZQy66nDXkostZQy66nDXkostZQy66nDXkostZQy66nDXkhsuNNeSGy4015IbL
jTXkhsuNNeSGy4015IbLjTXkhsuNNeSGy4015IbLjTXkhsuNNeSGy4015IbLjTXkhsuNNeSGy4015IbLjTXkxhqksYbcWIM01pAb
EjjWkBsSONaQGxI41pAbEjjWkBsSONaQGxI41pAbEjjWkBsSONaQGxI41pAbEjjWkBtrkMYacoMQxxpygxDHGnKDEMcacoMQxxpy
gxDHGnKDEMcacoMQxxpygxDHGnKDEMcacoMQxxpygxDHGnKDEMcacoMQxxpygxDHGnKDEMcacoMQxxpygxDHGnKDEMcacoMQxxpy
gxDHGnJjDdJYQ26sQRpryI01SGMNubEGaawhN9YgjTXkxhqksYbcWIM01pAba5DGGnLjddSxhtww5LGG3DDksYbcMOSxhtww5LGG
3DDksYbcMOSxhtww5LGG3KDgsYbcoOCxhtyg4LGG3KDgsYbcoOCxhtyPAbDJAQWPNeQGBY815IbojjXkhuiONeSG6I415IbojjXk
huiONeSG6I415IbojjXkHgbAJgeiO9aQG6I71pAbojvWkBswO9aQGzA71pAbMDvWkBswO9aQGzA71pAbMDvWkHsZAJscwOxYQ27A
7FhDbsDsWENuwOxYQ27A7FhDbsDsWENuwOxYQ36EWWvIjzBrDfkRZq0hP8DsWkN+gNm1hvwAs2sN+QFm1xryA8yuNeQHmF1ryA8w
u9aQH2B2rSE/wOxaQ36A2bWG/ACzaw35AWbXGvIDzK415AeYXWvIDzC71pAfYHatIT/A7FpDfoDZtYb8ALNrDfkBZtca8gPMrjXk
B5hda8gPMLvWkB9gdq0hP8DsWkN+gNm1hvwAs2sN+QFm1xryA8yuNeQHmF1ryA8wu9aQH2B2rSE/wOxaQ36A2bWG/ACzaw35AWbX
GvIDzK415AeYXWvIDzC71pAfYHatIT/A7FpDfoDZtYb8ALNrDfkBZtca8gPMrjXkB5hda8gPMLvWkB9gdq0hP8DsWkN+gNm1hvwA
s2sN+QFm1xryA8yuNeQHmF1ryA8wu9aQH2B2rSE/wOxaQ36A2bWG/ACzaw35AWbXGvIDzK415IfFvWsN+UF01xryg+iuNeQH0V1r
yA+iu9aQH0R3rSE/iO5aQ34Q3bWG/CC6aw35YXHvWkN+oOC1hvxAwWsN+YGC1xryAwWvNeQHCl5ryA8UvNaQHyh4rSE/UPBaQ36g
4LWG/EDBaw35gYLXGvLD4t61hvxgyGsN+cGQ1xrygyGvNeQHQ15ryA+GvNaQHwx5rSE/GPJaQ34w5LWG/GDIaw35wZDXGvKDIa81
5AdDXmvID4a81pAfDHmtIQ8Mea0hDwx5rSEPDHmtIc9fQ/7aBfxsYaLw2MJC4bWFjcKwhQ+FaQsHhWULF4U2OX8N+Su0yflryF+h
Tc5fQ/4KbXIOkmMNeQ6SYw15DpJjDXkOkmMNeQ6SYw15DpJjDXkOkmMNeS6SYw15LpJjDXkukmMNeS6SYw15LpJjDXkukmMNeS6S
Yw15LpJjDXkukmMNeS6SYw15AsmxhjyB5FhDnkByrCFPIDnWkCeQHGvIE0iONeQJJMca8gSSYw15AsmxhjyB5FhDnkRyrCFPIjnW
kCeRHGvIk0iONeRJJMca8iSSYw15EsmxhjyJ5FhDnkRyrCFPIjnWkKeQHGvIU0iONeQpJMca8hSSYw15CsmxhjyF5FhDnkJyrCFP
ITnWkKeQHGvIU0iONeRpJMca8jSSYw15GsmxhjyN5FhDnkZyrCFPIznWkKeRHGvI00iONeRpJMca8jSSYw15HpJjDXkekmMNeR6S
Yw15HpJjDXkekmMNeR6SYw15HpJjDXkekmMNeR6SYw15HpJjDXkGybGGPIPkWEOeQXKsIc8gOdaQZ5Aca8gzSI415BkkxxryDJJj
DXkGybGGPIPkWEOeRXKsIc/yPNrkLM+jTc7iPFpDnsV5tIY8i/NoDXkW59Ea8izOozXk/eE8WkPeH64A1pD3hyuANeSl6FpDXoqu
NeSF6B5ryAvRPdaQF6J7rCEvRPdYQ16I7rGGvBDdYw15IbrHGvJCdI815IXoHmvIC9E91pAXonusIS9E91hDXojusYa8EN1jDXkh
usca8kJ0jzXkhegea8gL0T3WkBeie6whL0T3WENeiO6xhrwQ3WMNeSG6xxryQnSPNeSF6B5ryAvRPdaQF6J7rCEvRPdYQ16I7rGG
vBDdYw15IbrHGvJCdI815IXoHmvIC9E91pAXonusIS9E91hDXojusYa8EN1jDXkhusca8kJ0jzXkhegea8gL0T3WkBeie6whL0T3
WENeiO6xhrwQ3WMNeSG6xxryQnSPNeSF6B5ryAvRPdaQF6J7rCEvRPdYQ16I7rGGvBDdYw15IbrHGvJCdI815IXoHmvIC9E91pAX
onusIS9E91hDXojusYa8EN1jDXkhusca8kJ0jzXkhegea8gL0T3WkBeie6whL0T3WENeiO6xhrwQ3WMNeSG6xxryQnSPNeSF6B5r
yAvRPdaQF6J7rCEvRPdYQ16I7rGGvBDdYw15IbrHGvJCdI815IXoHmvIC9E91pAXonusIS9E91hDXojusYa8EN1jDXkXybGGvIvk
WENeGPKxhrww5GMNeWHIxxrywpCPNeSFIR9ryAtDPtaQF4Z8pCH3D4Z8pCH3D4Z8pCH3D4Z8pCH3D4Z8pCH3D4Z8pCH3D4Z8pSH3
D4Z8pSH3D4Z8pSH3D4Z8pSH3D4Z8fzY5MOT7s8mBId+fTQ4M+f5scmDI92eTA0O+P5scGPI9Njkw5HtscmDI99jkwJDvscmBId9j
kwNDvscmB4Z8j00ODPkemxwY8j02OTDke2xyYMj32uTAkO+1yYEh32uTA0O+1yYHhnyvTQ4M+V6bHBjyvTY5MOR7bXJgyPfa5MCQ
77XJgSHfsMmBId+wyYEh37DJgSHfsMmBId+wyYEh37DJgSHfsMmBId+wyYEh37DJgSHfsMmBId+0yYEh37TJgSHftMmBId+0yYEh
37TJgSHftMmBId+0yYEh37TJgSHftMmBId+0yYEh37LJgSHfssmBId+yyYEh37LJgSHfssmBId+yyYEh37LJgejesslpnkebnOZ5
tMmB6N62yYHo3rbJgejetsmB6N62yYHo3rbJgejetsmB6N62yYHo3rbJgejetsmB6N62yYHo3meTA9G9zyYHMHufTQ5g9j6bHMDs
fTY5gNn7bHIAs/fZ5ABm77PJAczeZ5MzDIBNDmD2jk0OYPaOTQ5g9o5NDmD2jk0OYPaOTQ5g9o5NDmD2jk0OYPaOTQ5g9o5NDmD2
jk0OYPauTQ5g9kpD7gOYvdKQ+wBmrzTkPoDZaw35AGavNeQDmL3WkA9h1hryIcxaQz6EWWvIBzAb1pAPYDasIR/AbFhDPoDZsIZ8
ALNhDfkAZsMa8gHMhjXkA5gNa8gHMBvWkA9gNqwhH8BsWEM+gNmwhnwAs2EN+QBmwxryAcyGNeQDmA1ryAcwG9aQD2A2rCEfwGxY
Qz6X59EmB0wa1pAPmDSsIR8waVhDPmDSsIZ8wKRhDfmAScMa8gGThjXkAyYNa8gHTBrWkA+YNKwhHzBpWEM+YNKwhnzApGEN+YBJ
wxryAZOGNeQDJg1ryAdMGtaQD5g0rCEfMGlYQz5g0rCGfMCkYQ35gEnDGvIBk4Y15AMmDWvIB0wa1pAPmDSsIR8waVhDPmDSsIZ8
wKRhDfmAScMa8gGThjXkAyYNa8gHS23DGvLBUtuwhnwAs2EN+QBmwxryAcyGNeQDmA1ryAcwG9aQD2A2rCEfwGxYQz6A2bCGfACz
YQ35AGbDGvIBzIY15AOYDWvIBzAb1pAPYDasIR/AbFhDPlhqG9aQD0Q3rCEfiG5YQz4Q3bCGfCC6YQ35QHTDGvKB6IY15APRDWvI
B6Ib1pAPRDesIR+IblhDPhDdsIZ8ILphDflAdMMa8oHohjXkA9ENa8gHohvWkA9EN6whH4huWEM+gNmwhnx/DMDaQgTAGvIFzIY1
5AuYDWvIFzAb1pAvYDasIV/AbFhDvoDZsIZ8CbPWkC9h1hryJcxaQ76A2bSGfAGzaQ35AmbTGvIFzKY15AuYTWvIFzCb1pAvYDat
IV/AbFpDvoDZtIZ8AbNpDfkCZtMa8gXMpjXkC5hNa8gXMJvWkC9gNq0hX/hqWkO+8NW0hnyDp8MmJ3g6bHKCp8MmB76a1pAvfDWt
IV/4alpDvvDVtIZ84atpDfnCV9Ma8oWvpjXkC19Na8gXvprWkC98Na0hX/hqWkO+8NW0hnzhq2kN+cJX0xryha+mNeQLX01ryBe+
mtaQL3w1rSFf+GpaQ77w1bSGfOGraQ35gknTGvKFdqY15AvtTGvIF2iZ1pAv0DKtIV+gZVpDvs3TYZMDtExryLd5Hm1ygJZpDfkC
LdMa8gVapjXkC7RMa8gXaJnWkC/QMq0hX6BlWkO+QMu0hnyBlmkN+QIt0xryBVqmNeQLtExryBdomdaQL9AyrSFfoGVaQ75Ay7SG
fIGWaQ35Ai3TGvIFWqY15Au0TGvIF2iZ1pAv0DKtIV+gZVpDvkDLtIZ8gZZpDfkCLdMa8gVapjXkC7RMa8gXaJnWkC/QMq0hX6Bl
WkO+WIaa1pAvtDOtIQe0M60hB9AyrSEH0DKtIQfQMq0hB9AyrSEH0DKtIcePAVhbiABYQw6gZVpDDtqjNeSgPVpDDtqjNeSgPVpD
DtqjNeSgPVpDDtqjNeSgPVpDDthjWUMO2GNZQw7YY1lDDthjWUMO2GNZQw7YY1lDDthjWUMOLAota8iBt/XLGnLgbf2yhhxg0rKG
HGDSsoYcYNKyhhxg0rKGHGDSsoYcYNKyhhxg0rKGHGDSsoYcYNKyhhzBANjkQDvLGnJAO8sackA7yxpyQDvLGnJAO8sackA7yxpy
QDvLGnJAO8sackA7yxpyQDvLGnJAO8sackA7yxpyQDvLGnJAO8sackA7yxpyYDVpWUMOMGlZQw6sJi1ryAFfLWvIAV8ta8iB1aRl
DTkAs2UNOQCzZQ05ALNlDTkAs2UNOQCzZQ05ALNlDTkAs2UNOQCzZQ05ALNlDTkAs2UNOQCzZQ05ALNlDTkAs2UNOQCzZQ05ALNl
DTkAs2UNOQCzZQ05ALNlDTkAs2UNOQCzZQ05ALNlDTkAs2UNOQCzZQ05ALNlDTkAs2UNOQCzZQ05ALNlDTkAs2UNOQCzZQ05ALNl
DTkAs2UNOQCzZQ05ALNlDTkAs2UNOQCzZQ05ALNlDTkAs2UNOQCzZQ05ALNlDTkBs2UNObEMtawhJ0S3rCEnRLesISdEt6whJ0S3
rCEnRLesISdEt6whJ0S3rCEnRLesISeWoZY15AQFlzXkBAWXNeQEBZc15AQFlzXkBAWXNeQEBZc15AQFlzXkBAWXNeQkBVtDTlBw
W0NOUHBbQ05QcFtDTlBwW0NOUHBbQ05QcFtDTlBwW0NOUHBbQ05QcFtDTlBwW0NOUHBbQ05QcFtDTlBwW0NOUHBbQ05QcFtDTlBw
W0NOUHBbQ04sfG1ryAkK7v+j7O2ONbl1dklXjgnFXwCXx4FjwDgxNoxt49jU0pZ6q1JfQzmK0EVHAOutIp8igSRIWoa8NwVglQMU
fC1D3kDB1zLkDRR8LUPeQMHXMuQNFHwtQ95Awdcy5A0UfC1D3kDB1zLkDRR8LUPeh61qlQPYdS1D3iBI1zLkDYJ0LUPeQBbXMuQd
fFSrnOSjWuUAWVzLkDeQxbUMeQNZXMuQN5DFtQx5A1lcy5A3kMW1DHkDWVzLkDeQxbUMeQNZXMuQN5DFtQx5A1lcy5A3kMW1DHkD
WVzLkDeQxbUMeQNZXMuQN5DFtQx5A1lcy5A3kMW1DHkDWVzLkA+QxbUM+QBZXMuQD5DFtQz5AFlcy5APkMW1DPkAWVzLkA+QxbUM
+QBZXMuQD5DFtQz5AFlcy5APkMW1DPkAWVzLkA+QxbUM+QBZXMuQD5DFtQz5AFlcy5APkMW1DPkAWVzLkA+QxbUM+QBZXMuQD5GF
ZciHyMIy5ENkYRnyIbKwDPkQWViGfIgsLEM+TDwtQz6oQbqWIR9mrJYhH2asliEfZqyWIR9mrJYhH2asliEfZqyWIR9mrJYhH2as
liEfZqyWIR9mrJYhH2asliEfZqyWIR8UL13LkA+Kl65lyAfFS9cy5MPk2jLkcygAqxzUIIVlyAc1SGEZ8kENUliGfFCDFJYhH9Qg
hWXIBzVIYRnyQQ1SWIZ8UIMUliEf1CCFZcgHWCYsQz4oJQrLkA9KicIy5AMQFJYhH4CgsAz5oJQoLEM+KCUKy5APSonCMuSDUqKw
DPmglCgsQz4oJQrLkA9KicIy5AMuF5YhH3C5sAz5gMuFZcgHXC4sQz7gcmEZ8gGXC8uQD7hcWIZ8wOXCMuQDLheWIR9wubAM+YDL
hWXIB1wuLEM+4HJhGfIBlwvLkA+4XFiGfMDlwjLkAy4XliEfcLmwDPmAy4VlyAdcLixDPuByYRnyAZcLy5AvuFxYhnzB5cIy5Asu
F5YhX3C5sAz5gsuFZcgXXC4sQ76DjVPWEY1jGfIFegrLkC/QU1iGfIGewjLkC/QUliFfoKewDPkCPYVlyBfoKSxDvkBPYRnyBXoK
y5Av0FNYhnyBnsIy5Av0FJYhX6CnsAz5olomLEO+qJYJy5AvqmXCMuSLapmwDPmiWiYsQ76olgnLkC+qZcIy5ItqmbAM+aJaJixD
vqiWCcuQL6BlWIZ8AS3DMuQLaBmWIV9Ay7AM+QJahmXIF9AyLEO+gJZhGfIFtAzLkC+gZViGfAEtwzLkC2gZliFfQMuwDPkCWoZl
yBfQMixDvoCWYRnyBbQMy5AvoGVYhnyx4zIsQ76gnWEZ8gXtDMuQL2mnZciXuZVlyJe5lWXIl7mVZciXuZVlyJe5lWXIF7lVWoZ8
kVulZcgXuVVahhzIrdIy5EBulZYhB3KrtAw5kFulZciB3CotQw7kVmkZcqDmIS1DDtQ8pGXIgZqHtAw5UPOQliEHah7SMuQYfEer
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
y5A3CibTMuSNsre0DHmj7C0tQ96oXkvLkDfOtU7LkLmpMC1D3rhoIC1D3tjCkJYhb1Q9pWXIOykAqxxUPaVlyBtVT2kZ8kbVU1qG
fB7+olQO77dKy5B5v1Vahsz7rdIyZN5vlZYh89KotAyZl0alZci8NCotQ+alUWkZMi+NSsuQeWlUWoZ8mJRZhnyY6ViGfJjpWIZ8
Dh2tchjLWYbMu5/SMmTe/ZSWIfPup7QMmdvD0zJkbg9Py5B5Z1Bahsw7g9Iy5MM4xzLkwxjAMmTeUpSWIfOWorQMmbcUpWXIvKUo
LUM+THUtQ76EXZYhX445liFfgiDLkC9BkGXIl4OVZciXfNUy5Mus3DLki6y8LEO+yMrLMuSLrLwsQ76Hj2qVc/ioVjmHj2qVg3G1
LEO+GFfLMuR7+ahWOZePapWD4bEsQ74IrcsyZB70UZYh89iNsgyZx26UZcg8dqMsQw6szpdlyDwEoyxDjsFWTeuI79Ey5MAie1mG
HFhkL8uQA4vsZRlyIF4ty5CD46plyNwdXJYhBw6JKsuQE6e+l2XI+fAX0zoWHKVykl+HZciJ2pWyDDn5WVmGnPysLENOflaWISc/
K8uQk5+VZcjJz8oy5ETtSlmGnKhdKcuQE6yjLEPmTYVlGTJvKizLkBOsoyxD5g7osgw5UfRSliEnil7KMuQElinLkBNYpixDTmCZ
sgyZF0eWZcjcV16WIXNfeVmGnEiRyjLkRIpUliEnUqSyDDmxVl6WISdnZMuQEyCoLENOrAaWZciJ5aeyDDmx/FSWISeWn8oy5ASW
KcuQE1imLENOYJmyDDmx/FSWIfN8gLIMmTeHlmXIvDm0LENOrLCUZciJFZayDDmxwlKWISdWWMoy5GS8ahly4lDTsgw5cahpWYac
uKaqLENOprqWISdTXcuQeZZFWYbMsyzKMmSeZVGWIfMsi7IMuTjNWYZc2FFSliEXdpSUZciFHSVlGXJxtrIMuThbWYZcWO8oy5CL
XM4yZN4dXJYh80ySsgyZZ5KUZcg8k6QsQ+aZJGUZMo8WKcuQebRIWYZcwcaxyvkuW7xlyFY53xn5dbTK+c7Ir6NTzntYxoHjso4X
jts6BhyPdJz8xWsd+YthHROOaR0LjiUdFxwlQw4cnpCPZMiBwxPyGVY5X6CXz7DK2ZDcsMo5/EWrnMNftMo5kNywyjmQ3LDKOZDc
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
Zmpu7XyNsYusmoWey5KJahZ6/rgH/mt8O+MF4+iMA8bZGSeMqzNG0zXJ2+WqUHOH6X+uXP8ad+0MwF+ja2fMzfVZgKnRNSRCy/pU
Q1WXnSXGvPpkZ9VlZ4lBrWbbyOi+2TYyuq/LzngQZHXZGY9BqS474zEo1WVnPAaluuyMx6BUl50lBsHqsjOm5rW6HkRlSHXJGy6Y
j+Y61/9cVf817noQ+82qy+0SEXt1uV1iL2J1uV0CEDZ3v/7nXvuvcdeDAHa1ux7EzFS760GUy9Zn4ak+C0/1WXiqz8JT7bYV0fO7
bUX0fJcyJufKLmXEFcFRXcqYQBrVpYwJpFFdysiNR9WljIk9udWljAmCVaf7DlCEVJ9CrfoUatWnUKs+hVr1yerqts0EHdy2maCD
LulLEIzqkr4Ewagu6Utg3OqSvkRpTXVJX6K0prqkDzdWR3VJX+J4l+qSPt5sWNH1IChadTkhT9SqLifkiVrN1bo/xujB6HqQkW10
PYhliYquB7HRpKLrQZRNNJf2Dt6WG82lvT/G6MHsehB4pLLrQSwXVJcqs3aoulSZtUPVpcqsCKouVS6cl1ddqlwAL9WlyoWdYdXU
aN3C4klzd/CPMXqwS7QL9y5Vl2jzeJfm7uDXGLUb1eXh3BJbXR5eWP+uLg/njtnq8nAWedVnibT+vkT6rpA+n3+Nz7/m519tM310
8Bq3zXRh3DXTpPH9PFR8/pWff3Va/FbOZHP98I9xwrjT4rfIP58uT0a5Wj5dnlzf+Dibu4r/c63z1/g0xoPGtzE+fOZPH4xPH4yP
2OZHbPMjtvkR21yff+3Pv87nXx89zM+zNPni+xrr+xrz86jr86hNxhcopHuNP2+yPm+yPm+yPm+y2kaHqpqs649rbr/GXTtc9H2T
G/1xm9vXeDbGCy3cLLjFX2clNRYsRWqW0+OvtdrOYv6rxfpXi/tvFvmvz5H/+hz5r8/xZyjcWfz7k8a/WuS/WPx1tv/vLdafu5oa
i4/S3/+arYbvqgk1UY0xNqpF+5dZ09hguz92otuy6j92otuy6j+2gNuy6vhHZV+D7f7YaGnLqn+2gemy6p9dYiyr7oxRwtpgu+Cq
Z1eU/bPNShdlv8WhRxdlB3cRd0XZwVXPrig7uBElGmz3ip3GTQ/GP1ojOmMWkmdnzNaozpg13k0P8jz16KamZF1xNzXxdqbopiYS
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
"""
# ==== FIN TRASLADOS ====

# ==== INICIO DATOS DE PROYECTOS ====
# Generado por desarrollo/generar_datos_valorizacion.py a partir del Excel de proyectos
# (hoja 'Proy x Mpio'). No editar a mano: regenerar con ese programa.
# estado: '000' no gravado | '001' tiene proyectos | 'NO_APLICA' | 'CONDONADA'

FUENTE_DATOS = 'INFORMACION PROYECTOS DE VALORIZACION (1).xlsx'

MUNICIPIOS_VALORIZACION = {'ABEJORRAL': {'cod_mpio': '002',
               'estado': '001',
               'nota': '',
               'proyectos': [{'anio': 1990,
                              'codigo': '007',
                              'fecha_resolucion': '1990-02-20',
                              'obra': 'PUENTE EL ORO SOBRE EL RIO ARMA',
                              'resolucion': '1'}],
               'texto_hoja': '007 - PUENTE EL ORO SOBRE EL RIO ARMA'},
 'ABRIAQUI': {'cod_mpio': '004',
              'estado': '000',
              'nota': '',
              'proyectos': [],
              'texto_hoja': '000 - NO GRAVADO'},
 'ALEJANDRIA': {'cod_mpio': '021',
                'estado': '001',
                'nota': '',
                'proyectos': [{'anio': 1995,
                               'codigo': '772',
                               'fecha_inicio': '1996-02-28',
                               'fecha_resolucion': '1995-11-29',
                               'fecha_vencimiento': '1999-01-01',
                               'obra': 'GUATAPE - SAN RAFAEL - SAN CARLOS',
                               'oficinas_registro': ['018 - MARINILLA'],
                               'resolucion': '772'}],
                'texto_hoja': '772 - GUATAPE - SAN RAFAEL - SAN CARLOS'},
 'AMAGA': {'cod_mpio': '030',
           'estado': '001',
           'nota': '',
           'proyectos': [{'anio': 1981,
                          'codigo': '064',
                          'fecha_resolucion': '1981-12-10',
                          'obra': 'CAMILOCE - EL CINCO - FREDONIA',
                          'resolucion': '17'},
                         {'anio': 1991,
                          'codigo': '033',
                          'fecha_resolucion': '1991-04-25',
                          'obra': 'ALBANIA - TITIRIBI',
                          'resolucion': '20'}],
           'texto_hoja': '064 - CAMILOCE - EL CINCO - FREDONIA\n  033 - ALBANIA - TITIRIBI'},
 'AMALFI': {'cod_mpio': '031',
            'estado': '001',
            'nota': '',
            'proyectos': [{'anio': 2015,
                           'codigo': '200',
                           'fecha_inicio': '2016-05-01',
                           'fecha_resolucion': '2015-11-20',
                           'fecha_vencimiento': '2021-04-01',
                           'obra': 'EL LIMON - ANORI',
                           'oficinas_registro': ['003 - AMALFI'],
                           'resolucion': '305531'}],
            'texto_hoja': '200 - EL LIMON - ANORI'},
 'ANDES': {'cod_mpio': '034',
           'estado': '001',
           'nota': '',
           'proyectos': [{'anio': 2002,
                          'codigo': '017',
                          'fecha_inicio': '2002-03-31',
                          'fecha_resolucion': '2002-01-31',
                          'fecha_vencimiento': '2010-02-01',
                          'obra': 'ANDES - TAPARTO',
                          'oficinas_registro': ['004 - ANDES', '005 - CIUDAD BOLIVAR'],
                          'resolucion': '1008'}],
           'texto_hoja': '017 - ANDES - TAPARTO'},
 'ANGELOPOLIS': {'cod_mpio': '036',
                 'estado': '000',
                 'nota': '',
                 'proyectos': [],
                 'texto_hoja': '000 - NO GRAVADO'},
 'ANGOSTURA': {'cod_mpio': '038',
               'estado': '001',
               'nota': '',
               'proyectos': [{'anio': 1977,
                              'codigo': '021',
                              'fecha_resolucion': '1977-09-06',
                              'obra': 'GUADALUPE - RIO SAN PABLO',
                              'resolucion': '21'},
                             {'anio': 1973,
                              'codigo': '031',
                              'fecha_resolucion': '1973-03-08',
                              'obra': 'EL ROBLE - MINA VIEJA - MIRAFLORES',
                              'resolucion': '31'}],
               'texto_hoja': '021 - GUADALUPE - RIO SAN PABLO\n  031 - EL ROBLE - MINA VIEJA - MIRAFLORES'},
 'ANORI': {'cod_mpio': '040',
           'estado': '001',
           'nota': '',
           'proyectos': [{'anio': 2015,
                          'codigo': '200',
                          'fecha_inicio': '2016-05-01',
                          'fecha_resolucion': '2015-11-20',
                          'fecha_vencimiento': '2021-04-01',
                          'obra': 'EL LIMON - ANORI',
                          'oficinas_registro': ['003 - AMALFI'],
                          'resolucion': '305531'}],
           'texto_hoja': '200 - EL LIMON - ANORI'},
 'ANZA': {'cod_mpio': '044',
          'estado': '001',
          'nota': '',
          'proyectos': [{'anio': 1996,
                         'codigo': '014',
                         'fecha_inicio': '1996-07-31',
                         'fecha_resolucion': '1996-05-28',
                         'fecha_vencimiento': '2001-06-01',
                         'obra': 'BOLOMBOLO - SANTA FE DE ANT',
                         'oficinas_registro': ['004 - ANDES',
                                               '024 - ANTIOQUIA',
                                               '035 - URRAO',
                                               '036 - URRAO'],
                         'resolucion': '0422'}],
          'texto_hoja': '014 - BOLOMBOLO - SANTA FE DE ANT'},
 'APARTADO': {'cod_mpio': '045',
              'estado': '001',
              'nota': '',
              'proyectos': [{'anio': 1986,
                             'codigo': '050',
                             'fecha_resolucion': '1986-07-09',
                             'obra': 'ELECTRIF CHIGORODO - BARRANQUILLITA',
                             'resolucion': '49'}],
              'texto_hoja': '050 - ELECTRIF CHIGORODO - BARRANQUILLITA'},
 'ARBOLETES': {'cod_mpio': '051',
               'estado': 'CONDONADA',
               'nota': 'CONDONADA ORDENANZA 001',
               'proyectos': [{'codigo': '025', 'obra': 'ARBOLETES SAN JUAN DE URABA'}],
               'texto_hoja': '025 ARBOLETES SAN JUAN DE URABA'},
 'ARGELIA': {'cod_mpio': '055',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'ARMENIA': {'cod_mpio': '059',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 1996,
                            'codigo': '014',
                            'fecha_inicio': '1996-07-31',
                            'fecha_resolucion': '1996-05-28',
                            'fecha_vencimiento': '2001-06-01',
                            'obra': 'BOLOMBOLO - SANTA FE DE ANT',
                            'oficinas_registro': ['004 - ANDES',
                                                  '024 - ANTIOQUIA',
                                                  '035 - URRAO',
                                                  '036 - URRAO'],
                            'resolucion': '0422'}],
             'texto_hoja': '014 - BOLOMBOLO - SANTA FE DE ANT'},
 'BARBOSA': {'cod_mpio': '079',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 2005,
                            'codigo': '020',
                            'fecha_inicio': '2005-03-31',
                            'fecha_resolucion': '2005-01-25',
                            'fecha_vencimiento': '2010-02-01',
                            'obra': 'DOBLE CALZADA BELLO - HATILLO',
                            'oficinas_registro': ['012 - GIRARDOTA', '01N - MEDELLIN Z.NORTE'],
                            'resolucion': '0707'},
                           {'anio': 2014,
                            'codigo': '100',
                            'fecha_inicio': '2014-09-01',
                            'fecha_resolucion': '2014-08-04',
                            'fecha_vencimiento': '2019-08-01',
                            'obra': 'HATILLO - BARBOSA - PRADERA',
                            'oficinas_registro': ['012 - GIRARDOTA',
                                                  '025 - SANTA ROSA DE O.',
                                                  '026 - SANTO DOMINGO',
                                                  '038 - YOLOMBO'],
                            'resolucion': '120405'},
                           {'anio': 1983,
                            'codigo': '052',
                            'fecha_resolucion': '1983-05-18',
                            'obra': 'GIRARDOTA - CABILDO - HATILLO',
                            'resolucion': '4'}],
             'texto_hoja': '020 - DOBLE CALZADA BELLO - HATILLO\n'
                           '  100 - HATILLO - BARBOSA - PRADERA\n'
                           '  052 - GIRARDOTA - CABILDO - HATILLO'},
 'BELLO': {'cod_mpio': '088',
           'estado': '001',
           'nota': '',
           'proyectos': [{'anio': 2002,
                          'codigo': '019',
                          'fecha_inicio': '2002-08-31',
                          'fecha_resolucion': '2002-07-05',
                          'fecha_vencimiento': '2010-07-01',
                          'obra': 'PAJARITO - SAN PEDRO',
                          'oficinas_registro': ['01N - MEDELLIN Z.NORTE'],
                          'resolucion': '10929'}],
           'texto_hoja': '019 - PAJARITO - SAN PEDRO'},
 'BELMIRA': {'cod_mpio': '086',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 2002,
                            'codigo': '000',
                            'fecha_resolucion': '2002-03-22',
                            'nota_cruce': 'año tomado por nombre de obra (código distinto en hoja Proyectos)',
                            'obra': 'LLANOS DE CUIVA SAN JOSE DE LA MONTANA',
                            'resolucion': '3049'}],
             'texto_hoja': '000 - LLANOS DE CUIVA SAN JOSE DE LA     MONTAÑA'},
 'BETANIA': {'cod_mpio': '091',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 2002,
                            'codigo': '017',
                            'fecha_inicio': '2002-03-31',
                            'fecha_resolucion': '2002-01-31',
                            'fecha_vencimiento': '2010-02-01',
                            'obra': 'ANDES - TAPARTO',
                            'oficinas_registro': ['004 - ANDES', '005 - CIUDAD BOLIVAR'],
                            'resolucion': '1008'}],
             'texto_hoja': '017 - ANDES - TAPARTO'},
 'BETULIA': {'cod_mpio': '093',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 1998,
                            'codigo': '008',
                            'fecha_inicio': '1998-10-31',
                            'fecha_resolucion': '1998-09-16',
                            'fecha_vencimiento': '2007-05-01',
                            'obra': 'URRAO - BETULIA',
                            'oficinas_registro': ['035 - URRAO', '036 - URRAO'],
                            'resolucion': '1187'},
                           {'anio': 1996,
                            'codigo': '014',
                            'fecha_inicio': '1996-07-31',
                            'fecha_resolucion': '1996-05-28',
                            'fecha_vencimiento': '2001-06-01',
                            'obra': 'BOLOMBOLO - SANTA FE DE ANT',
                            'oficinas_registro': ['004 - ANDES',
                                                  '024 - ANTIOQUIA',
                                                  '035 - URRAO',
                                                  '036 - URRAO'],
                            'resolucion': '0422'}],
             'texto_hoja': '008 - URRAO - BETULIA\n  014 - BOLOMBOLO - SANTA FE DE ANT'},
 'BOLIVAR': {'cod_mpio': '101',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'BRICENO': {'cod_mpio': '107',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'BURITICA': {'cod_mpio': '113',
              'estado': '000',
              'nota': '',
              'proyectos': [],
              'texto_hoja': '000 - NO GRAVADO'},
 'CACERES': {'cod_mpio': '120',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'CAICEDO': {'cod_mpio': '125',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'CALDAS': {'cod_mpio': '129',
            'estado': '000',
            'nota': '',
            'proyectos': [],
            'texto_hoja': '000 - NO GRAVADO'},
 'CAMPAMENTO': {'cod_mpio': '134',
                'estado': '001',
                'nota': '',
                'proyectos': [{'anio': 1977,
                               'codigo': '021',
                               'fecha_resolucion': '1977-09-06',
                               'obra': 'GUADALUPE - RIO SAN PABLO',
                               'resolucion': '21'}],
                'texto_hoja': '021 - GUADALUPE - RIO SAN PABLO'},
 'CANASGORDAS': {'cod_mpio': '138',
                 'estado': '000',
                 'nota': '',
                 'proyectos': [],
                 'texto_hoja': '000 - NO GRAVADO'},
 'CARACOLI': {'cod_mpio': '142',
              'estado': '000',
              'nota': '',
              'proyectos': [],
              'texto_hoja': '000 - NO GRAVADO'},
 'CARAMANTA': {'cod_mpio': '145',
               'estado': '000',
               'nota': '',
               'proyectos': [],
               'texto_hoja': '000 - NO GRAVADO'},
 'CAREPA': {'cod_mpio': '147',
            'estado': '000',
            'nota': '',
            'proyectos': [],
            'texto_hoja': '000 - NO GRAVADO'},
 'CARMEN DE VIBORAL': {'cod_mpio': '148',
                       'estado': '000',
                       'nota': '',
                       'proyectos': [],
                       'texto_hoja': '000 - NO GRAVADO'},
 'CAROLINA': {'cod_mpio': '150',
              'estado': '001',
              'nota': '',
              'proyectos': [{'anio': 1997,
                             'codigo': '005',
                             'fecha_inicio': '1997-09-30',
                             'fecha_resolucion': '1997-08-11',
                             'fecha_vencimiento': '2002-08-01',
                             'obra': 'PTE GABINO - GOMEZ PLATA - CAROLINA',
                             'oficinas_registro': ['025 - SANTA ROSA DE O.'],
                             'resolucion': '1114'},
                            {'anio': 1973,
                             'codigo': '031',
                             'fecha_resolucion': '1973-03-08',
                             'obra': 'EL ROBLE - MINA VIEJA - MIRAFLORES',
                             'resolucion': '31'}],
              'texto_hoja': '005 - PTE GABINO - GOMEZ PLATA - CAROLINA\n'
                            '  031 - EL ROBLE - MINA VIEJA - MIRAFLORES'},
 'CAUCASIA': {'cod_mpio': '154',
              'estado': '001',
              'nota': '',
              'proyectos': [{'anio': 1999,
                             'codigo': '009',
                             'fecha_inicio': '1999-03-31',
                             'fecha_resolucion': '1999-02-11',
                             'fecha_vencimiento': '2007-08-01',
                             'obra': 'CAUCASIA - NECHI',
                             'oficinas_registro': ['015 - CAUCASIA', '037 - YARUMAL'],
                             'resolucion': '1029'},
                            {'codigo': '024', 'obra': 'PUERTO TRIANA - ZARAGOZA'}],
              'texto_hoja': '009 - CAUCASIA - NECHI\n  024 - PUERTO TRIANA - ZARAGOZA'},
 'CHIGORODO': {'cod_mpio': '172',
               'estado': '001',
               'nota': '',
               'proyectos': [{'anio': 1986,
                              'codigo': '050',
                              'fecha_resolucion': '1986-07-09',
                              'obra': 'ELECTRIF CHIGORODO - BARRANQUILLITA',
                              'resolucion': '49'},
                             {'anio': 1984,
                              'codigo': '051',
                              'fecha_resolucion': '1984-02-10',
                              'obra': 'ELECTRIF CHIGORODO - EL TRES - RIO LEON',
                              'resolucion': '3'}],
               'texto_hoja': '050 - ELECTRIF CHIGORODO - BARRANQUILLITA\n'
                             '  051 - ELECTRIF CHIGORODO - EL TRES - RIO LEON'},
 'CISNEROS': {'cod_mpio': '190',
              'estado': '000',
              'nota': '',
              'proyectos': [],
              'texto_hoja': '000 - NO GRAVADO'},
 'COCORNA': {'cod_mpio': '197',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'CONCEPCION': {'cod_mpio': '206',
                'estado': '000',
                'nota': '',
                'proyectos': [],
                'texto_hoja': '000 - NO GRAVADO'},
 'CONCORDIA': {'cod_mpio': '209',
               'estado': '001',
               'nota': '',
               'proyectos': [{'anio': 1996,
                              'codigo': '006',
                              'fecha_inicio': '1996-09-30',
                              'fecha_resolucion': '1996-07-24',
                              'fecha_vencimiento': '2001-12-01',
                              'obra': 'LA METIDA - CONCORDIA',
                              'oficinas_registro': ['004 - ANDES'],
                              'resolucion': '0659'},
                             {'anio': 1996,
                              'codigo': '014',
                              'fecha_inicio': '1996-07-31',
                              'fecha_resolucion': '1996-05-28',
                              'fecha_vencimiento': '2001-06-01',
                              'obra': 'BOLOMBOLO - SANTA FE DE ANT',
                              'oficinas_registro': ['004 - ANDES',
                                                    '024 - ANTIOQUIA',
                                                    '035 - URRAO',
                                                    '036 - URRAO'],
                              'resolucion': '0422'}],
               'texto_hoja': '006 - LA METIDA - CONCORDIA\n  014 - BOLOMBOLO - SANTA FE DE ANT'},
 'COPACABANA': {'cod_mpio': '212',
                'estado': '001',
                'nota': '',
                'proyectos': [{'anio': 2005,
                               'codigo': '020',
                               'fecha_inicio': '2005-03-31',
                               'fecha_resolucion': '2005-01-25',
                               'fecha_vencimiento': '2010-02-01',
                               'obra': 'DOBLE CALZADA BELLO - HATILLO',
                               'oficinas_registro': ['012 - GIRARDOTA', '01N - MEDELLIN Z.NORTE'],
                               'resolucion': '0707'}],
                'texto_hoja': '020 - DOBLE CALZADA BELLO - HATILLO'},
 'DABEIBA': {'cod_mpio': '234',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'DON MATIAS': {'cod_mpio': '237',
                'estado': '001',
                'nota': '',
                'proyectos': [{'anio': 1995,
                               'codigo': '612',
                               'fecha_inicio': '1995-08-31',
                               'fecha_resolucion': '1995-10-19',
                               'fecha_vencimiento': '1999-05-01',
                               'obra': 'DON MATIAS - ENTRERRIOS - SANTA ROSA',
                               'oficinas_registro': ['025 - SANTA ROSA DE O.'],
                               'resolucion': '612'},
                              {'anio': 2014,
                               'codigo': '100',
                               'fecha_inicio': '2014-09-01',
                               'fecha_resolucion': '2014-08-04',
                               'fecha_vencimiento': '2019-08-01',
                               'obra': 'HATILLO - BARBOSA - PRADERA',
                               'oficinas_registro': ['012 - GIRARDOTA',
                                                     '025 - SANTA ROSA DE O.',
                                                     '026 - SANTO DOMINGO',
                                                     '038 - YOLOMBO'],
                               'resolucion': '120405'}],
                'texto_hoja': '612 - DON MATIAS - ENTRERRIOS - SANTA ROSA\n'
                              '  100 - HATILLO - BARBOSA - PRADERA'},
 'EBEJICO': {'cod_mpio': '240',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 1996,
                            'codigo': '014',
                            'fecha_inicio': '1996-07-31',
                            'fecha_resolucion': '1996-05-28',
                            'fecha_vencimiento': '2001-06-01',
                            'obra': 'BOLOMBOLO - SANTA FE DE ANT',
                            'oficinas_registro': ['004 - ANDES',
                                                  '024 - ANTIOQUIA',
                                                  '035 - URRAO',
                                                  '036 - URRAO'],
                            'resolucion': '0422'},
                           {'anio': 2001,
                            'codigo': '016',
                            'fecha_resolucion': '2001-01-09',
                            'obra': 'TUNEL DE OCCIDENTE',
                            'resolucion': '020'}],
             'texto_hoja': '014 - BOLOMBOLO - SANTA FE DE ANT\n  016 - TUNEL DE OCCIDENTE'},
 'EL BAGRE': {'cod_mpio': '250',
              'estado': '001',
              'nota': 'Si en el vur no tiene valorizacion se puede hacer un no gravado.',
              'proyectos': [{'codigo': '024', 'obra': 'PUERTO TRIANA - ZARAGOZA'}],
              'texto_hoja': '024 - PUERTO TRIANA - ZARAGOZA'},
 'ENTRERRIOS': {'cod_mpio': '264',
                'estado': '001',
                'nota': '',
                'proyectos': [{'anio': 1991,
                               'codigo': '083',
                               'fecha_resolucion': '1991-12-03',
                               'obra': 'SAN PEDRO - ENTRERRIOS',
                               'resolucion': '83'},
                              {'anio': 1995,
                               'codigo': '612',
                               'fecha_inicio': '1995-08-31',
                               'fecha_resolucion': '1995-10-19',
                               'fecha_vencimiento': '1999-05-01',
                               'obra': 'DON MATIAS - ENTRERRIOS - SANTA ROSA',
                               'oficinas_registro': ['025 - SANTA ROSA DE O.'],
                               'resolucion': '612'}],
                'texto_hoja': '083 - SAN PEDRO - ENTRERRIOS\n  612 - DON MATIAS - ENTRERRIOS - SANTA ROSA'},
 'ENVIGADO': {'cod_mpio': '266',
              'estado': '001',
              'nota': '',
              'proyectos': [{'anio': 1990,
                             'codigo': '036',
                             'fecha_resolucion': '1990-06-28',
                             'obra': 'ALTO PALMAS',
                             'resolucion': '36'}],
              'texto_hoja': '036 - ALTO PALMAS'},
 'FREDONIA': {'cod_mpio': '282',
              'estado': '001',
              'nota': '',
              'proyectos': [{'anio': 1996,
                             'codigo': '004',
                             'fecha_inicio': '1997-02-28',
                             'fecha_resolucion': '1996-12-17',
                             'fecha_vencimiento': '2002-01-01',
                             'obra': 'FREDONIA - PUENTE IGLESIAS',
                             'oficinas_registro': ['010 - FREDONIA'],
                             'resolucion': '1495'},
                            {'anio': 1981,
                             'codigo': '064',
                             'fecha_resolucion': '1981-12-10',
                             'obra': 'CAMILOCE - EL CINCO - FREDONIA',
                             'resolucion': '17'}],
              'texto_hoja': '004 - FREDONIA - PUENTE IGLESIAS\n  064 - CAMILOCE - EL CINCO - FREDONIA'},
 'FRONTINO': {'cod_mpio': '284',
              'estado': '000',
              'nota': '',
              'proyectos': [],
              'texto_hoja': '000 - NO GRAVADO'},
 'GIRALDO': {'cod_mpio': '306',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'GIRARDOTA': {'cod_mpio': '308',
               'estado': '001',
               'nota': '',
               'proyectos': [{'anio': 2005,
                              'codigo': '020',
                              'fecha_inicio': '2005-03-31',
                              'fecha_resolucion': '2005-01-25',
                              'fecha_vencimiento': '2010-02-01',
                              'obra': 'DOBLE CALZADA BELLO - HATILLO',
                              'oficinas_registro': ['012 - GIRARDOTA', '01N - MEDELLIN Z.NORTE'],
                              'resolucion': '0707'},
                             {'anio': 1983,
                              'codigo': '052',
                              'fecha_resolucion': '1983-05-18',
                              'obra': 'GIRARDOTA - CABILDO - HATILLO',
                              'resolucion': '4'}],
               'texto_hoja': '020 - DOBLE CALZADA BELLO - HATILLO\n  052 - GIRARDOTA - CABILDO - HATILLO'},
 'GOMEZ PLATA': {'cod_mpio': '310',
                 'estado': '001',
                 'nota': '',
                 'proyectos': [{'anio': 1997,
                                'codigo': '005',
                                'fecha_inicio': '1997-09-30',
                                'fecha_resolucion': '1997-08-11',
                                'fecha_vencimiento': '2002-08-01',
                                'obra': 'PTE GABINO - GOMEZ PLATA - CAROLINA',
                                'oficinas_registro': ['025 - SANTA ROSA DE O.'],
                                'resolucion': '1114'},
                               {'anio': 2014,
                                'codigo': '100',
                                'fecha_inicio': '2014-09-01',
                                'fecha_resolucion': '2014-08-04',
                                'fecha_vencimiento': '2019-08-01',
                                'obra': 'HATILLO - BARBOSA - PRADERA',
                                'oficinas_registro': ['012 - GIRARDOTA',
                                                      '025 - SANTA ROSA DE O.',
                                                      '026 - SANTO DOMINGO',
                                                      '038 - YOLOMBO'],
                                'resolucion': '120405'}],
                 'texto_hoja': '005 - PTE GABINO - GOMEZ PLATA - CAROLINA\n'
                               '  100 - HATILLO - BARBOSA - PRADERA'},
 'GRANADA': {'cod_mpio': '313',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'GUADALUPE': {'cod_mpio': '315',
               'estado': '001',
               'nota': '',
               'proyectos': [{'anio': 1997,
                              'codigo': '005',
                              'fecha_inicio': '1997-09-30',
                              'fecha_resolucion': '1997-08-11',
                              'fecha_vencimiento': '2002-08-01',
                              'obra': 'PTE GABINO - GOMEZ PLATA - CAROLINA',
                              'oficinas_registro': ['025 - SANTA ROSA DE O.'],
                              'resolucion': '1114'},
                             {'anio': 1977,
                              'codigo': '021',
                              'fecha_resolucion': '1977-09-06',
                              'obra': 'GUADALUPE - RIO SAN PABLO',
                              'resolucion': '21'},
                             {'anio': 2014,
                              'codigo': '100',
                              'fecha_inicio': '2014-09-01',
                              'fecha_resolucion': '2014-08-04',
                              'fecha_vencimiento': '2019-08-01',
                              'obra': 'HATILLO - BARBOSA - PRADERA',
                              'oficinas_registro': ['012 - GIRARDOTA',
                                                    '025 - SANTA ROSA DE O.',
                                                    '026 - SANTO DOMINGO',
                                                    '038 - YOLOMBO'],
                              'resolucion': '120405'}],
               'texto_hoja': '005 - PTE GABINO - GOMEZ PLATA - CAROLINA\n'
                             '  021 - GUADALUPE - RIO SAN PABLO\n'
                             '  100 - HATILLO - BARBOSA - PRADERA'},
 'GUARNE': {'cod_mpio': '318',
            'estado': '000',
            'nota': '',
            'proyectos': [],
            'texto_hoja': '000 - NO GRAVADO'},
 'GUATAPE': {'cod_mpio': '321',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 1995,
                            'codigo': '772',
                            'fecha_inicio': '1996-02-28',
                            'fecha_resolucion': '1995-11-29',
                            'fecha_vencimiento': '1999-01-01',
                            'obra': 'GUATAPE - SAN RAFAEL - SAN CARLOS',
                            'oficinas_registro': ['018 - MARINILLA'],
                            'resolucion': '772'}],
             'texto_hoja': '772 - GUATAPE - SAN RAFAEL - SAN CARLOS'},
 'HELICONIA': {'cod_mpio': '347',
               'estado': '000',
               'nota': '',
               'proyectos': [],
               'texto_hoja': '000 - NO GRAVADO'},
 'HISPANIA': {'cod_mpio': '353',
              'estado': '000',
              'nota': '',
              'proyectos': [],
              'texto_hoja': '000 - NO GRAVADO'},
 'ITAGUI': {'cod_mpio': '360',
            'estado': '000',
            'nota': '',
            'proyectos': [],
            'texto_hoja': '000 - NO GRAVADO'},
 'ITUANGO': {'cod_mpio': '361',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'JARDIN': {'cod_mpio': '364',
            'estado': '000',
            'nota': '',
            'proyectos': [],
            'texto_hoja': '000 - NO GRAVADO'},
 'JERICO': {'cod_mpio': '368',
            'estado': '001',
            'nota': '',
            'proyectos': [{'anio': 1996,
                           'codigo': '002',
                           'fecha_inicio': '1996-09-30',
                           'fecha_resolucion': '1996-07-24',
                           'fecha_vencimiento': '2002-12-01',
                           'obra': 'JERICO - LA CASCADA - JAMAICA - TARSO',
                           'oficinas_registro': ['014 - JERICO'],
                           'resolucion': '0663'},
                          {'anio': 2018,
                           'codigo': '450',
                           'fecha_resolucion': '2018-08-14',
                           'obra': 'PUENTE IGLESIAS - LIBANO',
                           'resolucion': '60237812'}],
            'texto_hoja': '002 - JERICO - LA CASCADA - JAMAICA - TARSO\n  450 - PUENTE IGLESIAS - LIBANO'},
 'LA CEJA': {'cod_mpio': '376',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 1988,
                            'codigo': '065',
                            'fecha_resolucion': '1988-10-19',
                            'obra': 'CARABANCHEL - LA ARCADIA',
                            'resolucion': '65'},
                           {'anio': 1988,
                            'codigo': '066',
                            'fecha_resolucion': '1988-10-19',
                            'obra': 'EL RETIRO - PANTANILLO - LA CEJA',
                            'resolucion': '66'},
                           {'anio': 1985,
                            'codigo': '990',
                            'fecha_resolucion': '1985-06-16',
                            'obra': 'RIONEGRO - LA CEJA',
                            'resolucion': '18'}],
             'texto_hoja': '065 - CARABANCHEL - LA ARCADIA\n'
                           '  066 - EL RETIRO - PANTANILLO - LA CEJA\n'
                           '  990 - RIONEGRO - LA CEJA'},
 'LA ESTRELLA': {'cod_mpio': '380',
                 'estado': '000',
                 'nota': '',
                 'proyectos': [],
                 'texto_hoja': '000 - NO GRAVADO'},
 'LA PINTADA': {'cod_mpio': '390',
                'estado': '001',
                'nota': '',
                'proyectos': [{'anio': 1991,
                               'codigo': '085',
                               'fecha_resolucion': '1991-12-03',
                               'obra': 'PINTADA - VALPARAISO',
                               'resolucion': '85'},
                              {'anio': 1992,
                               'codigo': '086',
                               'fecha_resolucion': '1992-02-03',
                               'obra': 'PINTADA - BOLOMBOLO',
                               'resolucion': '1'}],
                'texto_hoja': '085 - PINTADA - VALPARAISO\n  086 - PINTADA - BOLOMBOLO'},
 'LA UNION': {'cod_mpio': '400',
              'estado': '000',
              'nota': '',
              'proyectos': [],
              'texto_hoja': '000 - NO GRAVADO'},
 'LIBORINA': {'cod_mpio': '411',
              'estado': '000',
              'nota': '',
              'proyectos': [],
              'texto_hoja': '000 - NO GRAVADO'},
 'MACEO': {'cod_mpio': '425', 'estado': '000', 'nota': '', 'proyectos': [], 'texto_hoja': '000 - NO GRAVADO'},
 'MARINILLA': {'cod_mpio': '440',
               'estado': '001',
               'nota': '',
               'proyectos': [{'anio': 1989,
                              'codigo': '049',
                              'fecha_resolucion': '1989-06-06',
                              'obra': 'MARINILLA - NUEVO PENOL',
                              'resolucion': '49'}],
               'texto_hoja': '049 - MARINILLA - NUEVO PEÑOL'},
 'MEDELLIN': {'cod_mpio': '001',
              'estado': 'NO_APLICA',
              'nota': '',
              'proyectos': [],
              'texto_hoja': 'NO APLICA'},
 'MONTEBELLO': {'cod_mpio': '467',
                'estado': '000',
                'nota': '',
                'proyectos': [],
                'texto_hoja': '000 - NO GRAVADO'},
 'MURINDO': {'cod_mpio': '475',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'MUTATA': {'cod_mpio': '480',
            'estado': '000',
            'nota': '',
            'proyectos': [],
            'texto_hoja': '000 - NO GRAVADO'},
 'NARINO': {'cod_mpio': '483',
            'estado': '000',
            'nota': '',
            'proyectos': [],
            'texto_hoja': '000 - NO GRAVADO'},
 'NECHI': {'cod_mpio': '495',
           'estado': '001',
           'nota': '',
           'proyectos': [{'anio': 1999,
                          'codigo': '009',
                          'fecha_inicio': '1999-03-31',
                          'fecha_resolucion': '1999-02-11',
                          'fecha_vencimiento': '2007-08-01',
                          'obra': 'CAUCASIA - NECHI',
                          'oficinas_registro': ['015 - CAUCASIA', '037 - YARUMAL'],
                          'resolucion': '1029'}],
           'texto_hoja': '009 - CAUCASIA - NECHI'},
 'NECOCLI': {'cod_mpio': '490',
             'estado': '001',
             'nota': 'Si en el vur no tiene valorizacion se puede hacer un no gravado.',
             'proyectos': [{'anio': 1978,
                            'codigo': '992',
                            'fecha_resolucion': '1978-03-16',
                            'obra': 'NECOCLI - RIO MULATOS',
                            'resolucion': '3'}],
             'texto_hoja': '992 - NECOCLI - RIO MULATOS'},
 'OLAYA': {'cod_mpio': '501',
           'estado': '001',
           'nota': '',
           'proyectos': [{'anio': 1987,
                          'codigo': '042',
                          'fecha_resolucion': '1987-10-01',
                          'obra': 'SOPETRAN - RIO CAUCA',
                          'resolucion': '42'},
                         {'anio': 2001,
                          'codigo': '016',
                          'fecha_resolucion': '2001-01-09',
                          'obra': 'TUNEL DE OCCIDENTE',
                          'resolucion': '020'}],
           'texto_hoja': '042 - SOPETRAN - RIO CAUCA\n  016 - TUNEL DE OCCIDENTE'},
 'PENOL': {'cod_mpio': '541',
           'estado': '001',
           'nota': '',
           'proyectos': [{'anio': 1989,
                          'codigo': '049',
                          'fecha_resolucion': '1989-06-06',
                          'obra': 'MARINILLA - NUEVO PENOL',
                          'resolucion': '49'},
                         {'anio': 1995,
                          'codigo': '772',
                          'fecha_inicio': '1996-02-28',
                          'fecha_resolucion': '1995-11-29',
                          'fecha_vencimiento': '1999-01-01',
                          'obra': 'GUATAPE - SAN RAFAEL - SAN CARLOS',
                          'oficinas_registro': ['018 - MARINILLA'],
                          'resolucion': '772'}],
           'texto_hoja': '049 - MARINILLA - NUEVO PEÑOL\n  772 - GUATAPE - SAN RAFAEL - SAN CARLOS'},
 'PEQUE': {'cod_mpio': '543', 'estado': '000', 'nota': '', 'proyectos': [], 'texto_hoja': '000 - NO GRAVADO'},
 'PUEBLO RICO': {'cod_mpio': '576',
                 'estado': '000',
                 'nota': '',
                 'proyectos': [],
                 'texto_hoja': '000 - NO GRAVADO'},
 'PUERTO BERRIO': {'cod_mpio': '579',
                   'estado': '001',
                   'nota': '',
                   'proyectos': [{'anio': 1980,
                                  'codigo': '080',
                                  'fecha_resolucion': '1980-08-19',
                                  'obra': 'SAN JUAN DE BEDOUT - BODEGAS - CHISPAS',
                                  'resolucion': '10'},
                                 {'anio': 1984,
                                  'codigo': '886',
                                  'fecha_resolucion': '1984-06-13',
                                  'obra': 'TRONCAL DE LA PAZ',
                                  'resolucion': '9'},
                                 {'anio': 2018,
                                  'codigo': '400',
                                  'fecha_resolucion': '2018-08-13',
                                  'obra': 'PUERTO TRIUNFO - PUERTO NARE',
                                  'resolucion': '60237706'}],
                   'texto_hoja': '080 - SAN JUAN DE BEDOUT - BODEGAS - CHISPAS\n'
                                 '  886 - TRONCAL DE LA PAZ\n'
                                 '  400 - PUERTO TRIUNFO - PUERTO NARE'},
 'PUERTO NARE': {'cod_mpio': '585',
                 'estado': '001',
                 'nota': '',
                 'proyectos': [{'anio': 1979,
                                'codigo': '022',
                                'fecha_resolucion': '1979-10-31',
                                'obra': 'NARICES - NARE - LA SIERRA',
                                'resolucion': '21'},
                               {'anio': 1984,
                                'codigo': '886',
                                'fecha_resolucion': '1984-06-13',
                                'obra': 'TRONCAL DE LA PAZ',
                                'resolucion': '9'},
                               {'anio': 2018,
                                'codigo': '400',
                                'fecha_resolucion': '2018-08-13',
                                'obra': 'PUERTO TRIUNFO - PUERTO NARE',
                                'resolucion': '60237706'}],
                 'texto_hoja': '022 - NARICES - NARE - LA SIERRA\n'
                               '  886 - TRONCAL DE LA PAZ\n'
                               '  400 - PUERTO TRIUNFO - PUERTO NARE'},
 'PUERTO TRIUNFO': {'cod_mpio': '591',
                    'estado': '001',
                    'nota': '',
                    'proyectos': [{'anio': 1979,
                                   'codigo': '022',
                                   'fecha_resolucion': '1979-10-31',
                                   'obra': 'NARICES - NARE - LA SIERRA',
                                   'resolucion': '21'},
                                  {'anio': 1984,
                                   'codigo': '886',
                                   'fecha_resolucion': '1984-06-13',
                                   'obra': 'TRONCAL DE LA PAZ',
                                   'resolucion': '9'},
                                  {'anio': 1985,
                                   'codigo': '885',
                                   'fecha_resolucion': '1985-04-20',
                                   'obra': 'ELECTRIF DORADAL',
                                   'resolucion': '8'},
                                  {'anio': 2018,
                                   'codigo': '400',
                                   'fecha_resolucion': '2018-08-13',
                                   'obra': 'PUERTO TRIUNFO - PUERTO NARE',
                                   'resolucion': '60237706'}],
                    'texto_hoja': '022 - NARICES - NARE - LA SIERRA\n'
                                  '  886 - TRONCAL DE LA PAZ\n'
                                  '  885 - ELECTRIF DORADAL\n'
                                  '  400 - PUERTO TRIUNFO - PUERTO NARE'},
 'REMEDIOS': {'cod_mpio': '604',
              'estado': '001',
              'nota': '',
              'proyectos': [{'anio': 1980,
                             'codigo': '080',
                             'fecha_resolucion': '1980-08-19',
                             'obra': 'SAN JUAN DE BEDOUT - BODEGAS - CHISPAS',
                             'resolucion': '10'}],
              'texto_hoja': '080 - SAN JUAN DE BEDOUT - BODEGAS - CHISPAS'},
 'RETIRO': {'cod_mpio': '607',
            'estado': '001',
            'nota': '',
            'proyectos': [{'anio': 1988,
                           'codigo': '065',
                           'fecha_resolucion': '1988-10-19',
                           'obra': 'CARABANCHEL - LA ARCADIA',
                           'resolucion': '65'},
                          {'anio': 1988,
                           'codigo': '066',
                           'fecha_resolucion': '1988-10-19',
                           'obra': 'EL RETIRO - PANTANILLO - LA CEJA',
                           'resolucion': '66'},
                          {'anio': 2018,
                           'codigo': '300',
                           'fecha_resolucion': '2018-07-18',
                           'obra': 'CARABANCHEL - LA ARCADIA',
                           'resolucion': '60232705'},
                          {'anio': 2018,
                           'codigo': '350',
                           'fecha_resolucion': '2018-07-18',
                           'obra': 'PURO CUERO - PUENTE CHAPINEROS',
                           'resolucion': '60232705'}],
            'texto_hoja': '065 - CARABANCHEL - LA ARCADIA\n'
                          '  066 - EL RETIRO - PANTANILLO - LA CEJA\n'
                          '  300 - CARABANCHEL - LA ARCADIA\n'
                          '  350 - PURO CUERO - PUENTE CHAPINEROS'},
 'RIONEGRO': {'cod_mpio': '615',
              'estado': '001',
              'nota': '',
              'proyectos': [{'anio': 1990,
                             'codigo': '036',
                             'fecha_resolucion': '1990-06-28',
                             'obra': 'ALTO PALMAS',
                             'resolucion': '36'},
                            {'anio': 1987,
                             'codigo': '087',
                             'fecha_resolucion': '1987-07-01',
                             'nota_cruce': 'año tomado por nombre de obra (código distinto en hoja '
                                           'Proyectos)',
                             'obra': 'TABLAZO - PAIMADO - GUAYABITO',
                             'resolucion': '017'},
                            {'anio': 1985,
                             'codigo': '990',
                             'fecha_resolucion': '1985-06-16',
                             'obra': 'RIONEGRO - LA CEJA',
                             'resolucion': '18'}],
              'texto_hoja': '036 - ALTO PALMAS\n'
                            '  087 - TABLAZO - PAIMADO - GUAYABITO\n'
                            '  990 - RIONEGRO - LA CEJA'},
 'SABANALARGA': {'cod_mpio': '628',
                 'estado': '000',
                 'nota': '',
                 'proyectos': [],
                 'texto_hoja': '000 - NO GRAVADO'},
 'SABANETA': {'cod_mpio': '631',
              'estado': '000',
              'nota': '',
              'proyectos': [],
              'texto_hoja': '000 - NO GRAVADO'},
 'SALGAR': {'cod_mpio': '642',
            'estado': '001',
            'nota': '',
            'proyectos': [{'anio': 1996,
                           'codigo': '006',
                           'fecha_inicio': '1996-09-30',
                           'fecha_resolucion': '1996-07-24',
                           'fecha_vencimiento': '2001-12-01',
                           'obra': 'LA METIDA - CONCORDIA',
                           'oficinas_registro': ['004 - ANDES'],
                           'resolucion': '0659'}],
            'texto_hoja': '006 - LA METIDA - CONCORDIA'},
 'SAN ANDRES DE C.': {'cod_mpio': '647',
                      'estado': '001',
                      'nota': '',
                      'proyectos': [{'anio': 2002,
                                     'codigo': '018',
                                     'fecha_inicio': '2002-05-31',
                                     'fecha_resolucion': '2002-03-22',
                                     'fecha_vencimiento': '2012-02-01',
                                     'obra': 'LLANOS DE CUIVA - SAN JOSE DE LA M.',
                                     'oficinas_registro': ['025 - SANTA ROSA DE O.',
                                                           '029 - SOPETRAN',
                                                           '037 - YARUMAL'],
                                     'resolucion': '3049'}],
                      'texto_hoja': '018 - LLANOS DE CUIVA - SAN JOSE DE LA M.'},
 'SAN CARLOS': {'cod_mpio': '649',
                'estado': '001',
                'nota': '',
                'proyectos': [{'anio': 1995,
                               'codigo': '772',
                               'fecha_inicio': '1996-02-28',
                               'fecha_resolucion': '1995-11-29',
                               'fecha_vencimiento': '1999-01-01',
                               'obra': 'GUATAPE - SAN RAFAEL - SAN CARLOS',
                               'oficinas_registro': ['018 - MARINILLA'],
                               'resolucion': '772'}],
                'texto_hoja': '772 - GUATAPE - SAN RAFAEL - SAN CARLOS'},
 'SAN FRANCISCO': {'cod_mpio': '652',
                   'estado': '000',
                   'nota': '',
                   'proyectos': [],
                   'texto_hoja': '000 - NO GRAVADO'},
 'SAN JERONIMO': {'cod_mpio': '656',
                  'estado': '001',
                  'nota': '',
                  'proyectos': [{'anio': 2001,
                                 'codigo': '016',
                                 'fecha_resolucion': '2001-01-09',
                                 'obra': 'TUNEL DE OCCIDENTE',
                                 'resolucion': '020'},
                                {'anio': 2018,
                                 'codigo': '250',
                                 'fecha_resolucion': '2018-07-16',
                                 'obra': 'SAN JERONIMO - LOMA HERMOSA',
                                 'resolucion': '60232128'}],
                  'texto_hoja': '016 - TUNEL DE OCCIDENTE\n  250 - SAN JERONIMO - LOMA HERMOSA'},
 'SAN JOSE DE LA M.': {'cod_mpio': '658',
                       'estado': '001',
                       'nota': '',
                       'proyectos': [{'anio': 2002,
                                      'codigo': '018',
                                      'fecha_inicio': '2002-05-31',
                                      'fecha_resolucion': '2002-03-22',
                                      'fecha_vencimiento': '2012-02-01',
                                      'obra': 'LLANOS DE CUIVA - SAN JOSE DE LA M.',
                                      'oficinas_registro': ['025 - SANTA ROSA DE O.',
                                                            '029 - SOPETRAN',
                                                            '037 - YARUMAL'],
                                      'resolucion': '3049'}],
                       'texto_hoja': '018 - LLANOS DE CUIVA - SAN JOSE DE LA M.'},
 'SAN JUAN DE URABA': {'cod_mpio': '659',
                       'estado': '000',
                       'nota': '',
                       'proyectos': [],
                       'texto_hoja': '000 - NO GRAVADO'},
 'SAN LUIS': {'cod_mpio': '660',
              'estado': '001',
              'nota': '',
              'proyectos': [{'anio': 2018,
                             'codigo': '400',
                             'fecha_resolucion': '2018-08-13',
                             'obra': 'PUERTO TRIUNFO - PUERTO NARE',
                             'resolucion': '60237706'}],
              'texto_hoja': '400 - PUERTO TRIUNFO - PUERTO NARE'},
 'SAN PEDRO DE LOS M.': {'cod_mpio': '664',
                         'estado': '001',
                         'nota': '',
                         'proyectos': [{'anio': 2002,
                                        'codigo': '019',
                                        'fecha_inicio': '2002-08-31',
                                        'fecha_resolucion': '2002-07-05',
                                        'fecha_vencimiento': '2010-07-01',
                                        'obra': 'PAJARITO - SAN PEDRO',
                                        'oficinas_registro': ['01N - MEDELLIN Z.NORTE'],
                                        'resolucion': '10929'},
                                       {'anio': 1991,
                                        'codigo': '083',
                                        'fecha_resolucion': '1991-12-03',
                                        'obra': 'SAN PEDRO - ENTRERRIOS',
                                        'resolucion': '83'}],
                         'texto_hoja': '019 - PAJARITO - SAN PEDRO\n  083 - SAN PEDRO - ENTRERRIOS'},
 'SAN PEDRO DE URABA': {'cod_mpio': '665',
                        'estado': '000',
                        'nota': '',
                        'proyectos': [],
                        'texto_hoja': '000 - NO GRAVADO'},
 'SAN RAFAEL': {'cod_mpio': '667',
                'estado': '001',
                'nota': '',
                'proyectos': [{'anio': 1995,
                               'codigo': '772',
                               'fecha_inicio': '1996-02-28',
                               'fecha_resolucion': '1995-11-29',
                               'fecha_vencimiento': '1999-01-01',
                               'obra': 'GUATAPE - SAN RAFAEL - SAN CARLOS',
                               'oficinas_registro': ['018 - MARINILLA'],
                               'resolucion': '772'}],
                'texto_hoja': '772 -  GUATAPE - SAN RAFAEL - SAN CARLOS'},
 'SAN ROQUE': {'cod_mpio': '670',
               'estado': '001',
               'nota': '',
               'proyectos': [{'anio': 1995,
                              'codigo': '772',
                              'fecha_inicio': '1996-02-28',
                              'fecha_resolucion': '1995-11-29',
                              'fecha_vencimiento': '1999-01-01',
                              'obra': 'GUATAPE - SAN RAFAEL - SAN CARLOS',
                              'oficinas_registro': ['018 - MARINILLA'],
                              'resolucion': '772'}],
               'texto_hoja': '772 -  GUATAPE - SAN RAFAEL - SAN CARLOS'},
 'SAN VICENTE': {'cod_mpio': '674',
                 'estado': '001',
                 'nota': 'Si en el vur no tiene valorizacion se puede hacer un no gravado.',
                 'proyectos': [{'anio': 1992,
                                'codigo': '991',
                                'fecha_resolucion': '1992-11-11',
                                'obra': 'AUTOPISTA - SAN VICENTE',
                                'resolucion': '5'}],
                 'texto_hoja': '991 - AUTOPISTA - SAN VICENTE'},
 'SANTA BARBARA': {'cod_mpio': '679',
                   'estado': '000',
                   'nota': '',
                   'proyectos': [],
                   'texto_hoja': '000 - NO GRAVADO'},
 'SANTA FE DE ANT': {'cod_mpio': '042',
                     'estado': '001',
                     'nota': '',
                     'proyectos': [{'anio': 1996,
                                    'codigo': '014',
                                    'fecha_inicio': '1996-07-31',
                                    'fecha_resolucion': '1996-05-28',
                                    'fecha_vencimiento': '2001-06-01',
                                    'obra': 'BOLOMBOLO - SANTA FE DE ANT',
                                    'oficinas_registro': ['004 - ANDES',
                                                          '024 - ANTIOQUIA',
                                                          '035 - URRAO',
                                                          '036 - URRAO'],
                                    'resolucion': '0422'},
                                   {'anio': 2001,
                                    'codigo': '016',
                                    'fecha_resolucion': '2001-01-09',
                                    'obra': 'TUNEL DE OCCIDENTE',
                                    'resolucion': '020'}],
                     'texto_hoja': '014 - BOLOMBOLO - SANTA FE DE ANT\n  016 - TUNEL DE OCCIDENTE'},
 'SANTA ROSA': {'cod_mpio': '686',
                'estado': '001',
                'nota': '',
                'proyectos': [{'anio': 2002,
                               'codigo': '018',
                               'fecha_inicio': '2002-05-31',
                               'fecha_resolucion': '2002-03-22',
                               'fecha_vencimiento': '2012-02-01',
                               'obra': 'LLANOS DE CUIVA - SAN JOSE DE LA M.',
                               'oficinas_registro': ['025 - SANTA ROSA DE O.',
                                                     '029 - SOPETRAN',
                                                     '037 - YARUMAL'],
                               'resolucion': '3049'},
                              {'anio': 1973,
                               'codigo': '031',
                               'fecha_resolucion': '1973-03-08',
                               'obra': 'EL ROBLE - MINA VIEJA - MIRAFLORES',
                               'resolucion': '31'},
                              {'anio': 1995,
                               'codigo': '612',
                               'fecha_inicio': '1995-08-31',
                               'fecha_resolucion': '1995-10-19',
                               'fecha_vencimiento': '1999-05-01',
                               'obra': 'DON MATIAS - ENTRERRIOS - SANTA ROSA',
                               'oficinas_registro': ['025 - SANTA ROSA DE O.'],
                               'resolucion': '612'},
                              {'anio': 2014,
                               'codigo': '100',
                               'fecha_inicio': '2014-09-01',
                               'fecha_resolucion': '2014-08-04',
                               'fecha_vencimiento': '2019-08-01',
                               'obra': 'HATILLO - BARBOSA - PRADERA',
                               'oficinas_registro': ['012 - GIRARDOTA',
                                                     '025 - SANTA ROSA DE O.',
                                                     '026 - SANTO DOMINGO',
                                                     '038 - YOLOMBO'],
                               'resolucion': '120405'}],
                'texto_hoja': '018 - LLANOS DE CUIVA - SAN JOSE DE LA M.\n'
                              '  031 - EL ROBLE - MINA VIEJA - MIRAFLORES\n'
                              '  612 - DON MATIAS - ENTRERRIOS - SANTA ROSA\n'
                              '  100 - HATILLO - BARBOSA - PRADERA'},
 'SANTO DOMINGO': {'cod_mpio': '690',
                   'estado': '001',
                   'nota': '',
                   'proyectos': [{'anio': 2014,
                                  'codigo': '100',
                                  'fecha_inicio': '2014-09-01',
                                  'fecha_resolucion': '2014-08-04',
                                  'fecha_vencimiento': '2019-08-01',
                                  'obra': 'HATILLO - BARBOSA - PRADERA',
                                  'oficinas_registro': ['012 - GIRARDOTA',
                                                        '025 - SANTA ROSA DE O.',
                                                        '026 - SANTO DOMINGO',
                                                        '038 - YOLOMBO'],
                                  'resolucion': '120405'}],
                   'texto_hoja': '100 - HATILLO - BARBOSA - PRADERA'},
 'SANTUARIO': {'cod_mpio': '697',
               'estado': '000',
               'nota': '',
               'proyectos': [],
               'texto_hoja': '000 - NO GRAVADO'},
 'SEGOVIA': {'cod_mpio': '736',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'SONSON': {'cod_mpio': '756',
            'estado': '001',
            'nota': '',
            'proyectos': [{'anio': 1985,
                           'codigo': '885',
                           'fecha_resolucion': '1985-04-20',
                           'obra': 'ELECTRIF DORADAL',
                           'resolucion': '8'}],
            'texto_hoja': '885 - ELECTRIF DORADAL'},
 'SOPETRAN': {'cod_mpio': '761',
              'estado': '001',
              'nota': '',
              'proyectos': [{'anio': 1987,
                             'codigo': '042',
                             'fecha_resolucion': '1987-10-01',
                             'obra': 'SOPETRAN - RIO CAUCA',
                             'resolucion': '42'},
                            {'anio': 2001,
                             'codigo': '016',
                             'fecha_resolucion': '2001-01-09',
                             'obra': 'TUNEL DE OCCIDENTE',
                             'resolucion': '020'}],
              'texto_hoja': '042 - SOPETRAN - RIO CAUCA\n  016 - TUNEL DE OCCIDENTE'},
 'TAMESIS': {'cod_mpio': '789',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 1996,
                            'codigo': '003',
                            'fecha_inicio': '1996-08-31',
                            'fecha_resolucion': '1996-06-26',
                            'fecha_vencimiento': '2001-07-01',
                            'obra': 'LA FABIANA - LA MESA',
                            'oficinas_registro': ['032- TAMESIS'],
                            'resolucion': '0525'},
                           {'anio': 2018,
                            'codigo': '450',
                            'fecha_resolucion': '2018-08-14',
                            'obra': 'PUENTE IGLESIAS - LIBANO',
                            'resolucion': '60237812'}],
             'texto_hoja': '003 - LA FABIANA - LA MESA\n  450 - PUENTE IGLESIAS - LIBANO'},
 'TARAZA': {'cod_mpio': '790',
            'estado': '001',
            'nota': 'Si en el vur no tiene valorizacion se puede hacer un no gravado.',
            'proyectos': [{'anio': 1979,
                           'codigo': '015',
                           'fecha_resolucion': '1979-08-16',
                           'obra': 'TARAZA - CANON DE IGLESIAS',
                           'resolucion': '15'}],
            'texto_hoja': '015 - TARAZA - CAÑON DE IGLESIAS'},
 'TARSO': {'cod_mpio': '792',
           'estado': '001',
           'nota': '',
           'proyectos': [{'anio': 1996,
                          'codigo': '002',
                          'fecha_inicio': '1996-09-30',
                          'fecha_resolucion': '1996-07-24',
                          'fecha_vencimiento': '2002-12-01',
                          'obra': 'JERICO - LA CASCADA - JAMAICA - TARSO',
                          'oficinas_registro': ['014 - JERICO'],
                          'resolucion': '0663'}],
           'texto_hoja': '002 - JERICO - LA CASCADA - JAMAICA - TARSO'},
 'TITIRIBI': {'cod_mpio': '809',
              'estado': '001',
              'nota': '',
              'proyectos': [{'anio': 1991,
                             'codigo': '033',
                             'fecha_resolucion': '1991-04-25',
                             'obra': 'ALBANIA - TITIRIBI',
                             'resolucion': '20'}],
              'texto_hoja': '033 - ALBANIA - TITIRIBI'},
 'TOLEDO': {'cod_mpio': '819',
            'estado': '000',
            'nota': '',
            'proyectos': [],
            'texto_hoja': '000 - NO GRAVADO'},
 'TURBO': {'cod_mpio': '837', 'estado': '000', 'nota': '', 'proyectos': [], 'texto_hoja': '000 - NO GRAVADO'},
 'URAMITA': {'cod_mpio': '842',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'URRAO': {'cod_mpio': '847',
           'estado': '001',
           'nota': '',
           'proyectos': [{'anio': 1998,
                          'codigo': '008',
                          'fecha_inicio': '1998-10-31',
                          'fecha_resolucion': '1998-09-16',
                          'fecha_vencimiento': '2007-05-01',
                          'obra': 'URRAO - BETULIA',
                          'oficinas_registro': ['035 - URRAO', '036 - URRAO'],
                          'resolucion': '1187'}],
           'texto_hoja': '008 - URRAO - BETULIA'},
 'VALDIVIA': {'cod_mpio': '854',
              'estado': '000',
              'nota': '',
              'proyectos': [],
              'texto_hoja': '000 - NO GRAVADO'},
 'VALPARAISO': {'cod_mpio': '856',
                'estado': '001',
                'nota': '',
                'proyectos': [{'anio': 1991,
                               'codigo': '085',
                               'fecha_resolucion': '1991-12-03',
                               'obra': 'PINTADA - VALPARAISO',
                               'resolucion': '85'}],
                'texto_hoja': '085 - PINTADA - VALPARAISO'},
 'VEGACHI': {'cod_mpio': '858',
             'estado': '000',
             'nota': '',
             'proyectos': [],
             'texto_hoja': '000 - NO GRAVADO'},
 'VENECIA': {'cod_mpio': '861',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 1996,
                            'codigo': '001',
                            'fecha_inicio': '1997-02-01',
                            'fecha_resolucion': '1996-12-18',
                            'fecha_vencimiento': '2002-01-01',
                            'obra': 'EL CINCO - VENECIA - BOLOMBOLO',
                            'oficinas_registro': ['010 - FREDONIA'],
                            'resolucion': '1500'},
                           {'anio': 1981,
                            'codigo': '064',
                            'fecha_resolucion': '1981-12-10',
                            'obra': 'CAMILOCE - EL CINCO - FREDONIA',
                            'resolucion': '17'}],
             'texto_hoja': '001 - EL CINCO - VENECIA - BOLOMBOLO\n  064 - CAMILOCE - EL CINCO - FREDONIA'},
 'VIGIA DEL FUERTE': {'cod_mpio': '873',
                      'estado': '000',
                      'nota': '',
                      'proyectos': [],
                      'texto_hoja': '000 - NO GRAVADO'},
 'YALI': {'cod_mpio': '885', 'estado': '000', 'nota': '', 'proyectos': [], 'texto_hoja': '000 - NO GRAVADO'},
 'YARUMAL': {'cod_mpio': '887',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 2002,
                            'codigo': '018',
                            'fecha_inicio': '2002-05-31',
                            'fecha_resolucion': '2002-03-22',
                            'fecha_vencimiento': '2012-02-01',
                            'obra': 'LLANOS DE CUIVA - SAN JOSE DE LA M.',
                            'oficinas_registro': ['025 - SANTA ROSA DE O.',
                                                  '029 - SOPETRAN',
                                                  '037 - YARUMAL'],
                            'resolucion': '3049'}],
             'texto_hoja': '018 - LLANOS DE CUIVA - SAN JOSE DE LA M.'},
 'YOLOMBO': {'cod_mpio': '890',
             'estado': '001',
             'nota': '',
             'proyectos': [{'anio': 2014,
                            'codigo': '100',
                            'fecha_inicio': '2014-09-01',
                            'fecha_resolucion': '2014-08-04',
                            'fecha_vencimiento': '2019-08-01',
                            'obra': 'HATILLO - BARBOSA - PRADERA',
                            'oficinas_registro': ['012 - GIRARDOTA',
                                                  '025 - SANTA ROSA DE O.',
                                                  '026 - SANTO DOMINGO',
                                                  '038 - YOLOMBO'],
                            'resolucion': '120405'}],
             'texto_hoja': '100 - HATILLO - BARBOSA - PRADERA'},
 'YONDO': {'cod_mpio': '893',
           'estado': '001',
           'nota': '',
           'proyectos': [{'anio': 1980,
                          'codigo': '080',
                          'fecha_resolucion': '1980-08-19',
                          'obra': 'SAN JUAN DE BEDOUT - BODEGAS - CHISPAS',
                          'resolucion': '10'}],
           'texto_hoja': '080 - SAN JUAN DE BEDOUT - BODEGAS - CHISPAS'},
 'ZARAGOZA': {'cod_mpio': '895',
              'estado': '001',
              'nota': 'Si en el vur no tiene valorizacion se puede hacer un no gravado.',
              'proyectos': [{'codigo': '024', 'obra': 'PUERTO TRIANA - ZARAGOZA'}],
              'texto_hoja': '024 - PUERTO TRIANA - ZARAGOZA'}}
# ==== FIN DATOS DE PROYECTOS ====


def registrar_error_inicio():
    """Guarda el error de arranque en un archivo y lo muestra (con pythonw no hay consola donde verlo)."""
    import traceback
    detalle = traceback.format_exc()
    ruta = CARPETA_USUARIO / "error_inicio.txt"
    try:
        CARPETA_USUARIO.mkdir(parents=True, exist_ok=True)
        ruta.write_text(f"{datetime.now():%Y-%m-%d %H:%M:%S} · versión {VERSION_APLICATIVO}\n\n{detalle}", encoding="utf-8")
    except OSError:
        pass
    try:
        aviso = tk.Tk()
        aviso.withdraw()
        messagebox.showerror("Consulta VUR", "El programa no pudo iniciar.\n\n"
                             f"{detalle.strip().splitlines()[-1]}\n\nEl detalle quedó en:\n{ruta}\n"
                             "Envíe ese archivo al desarrollador.", parent=aviso)
        aviso.destroy()
    except Exception:  # noqa: BLE001 - si ni siquiera Tk abre, queda el archivo
        pass


def python_sin_consola(ejecutable):
    """pythonw.exe junto al python.exe indicado (Windows), o None si no existe."""
    ruta = Path(ejecutable)
    if ruta.name.lower() != "python.exe":
        return None
    pyw = ruta.with_name("pythonw.exe")
    return pyw if pyw.exists() else None


def reabrir_sin_consola(sys):
    """Si el programa se abrió con python.exe (doble clic sobre el .py o un acceso directo viejo),
    Windows le pone una ventana negra de "Símbolo del sistema" y, al cerrarla, se cierra el programa.
    En ese caso se abre de nuevo con pythonw.exe (sin esa ventana) y esta copia termina.
    Para ver la consola a propósito (soporte): variable de entorno VUR_CON_CONSOLA=1."""
    if os.name != "nt" or os.environ.get("VUR_CON_CONSOLA"):
        return False
    try:
        import ctypes
        if not ctypes.windll.kernel32.GetConsoleWindow():
            return False          # ya está sin consola (pythonw)
    except (AttributeError, OSError):
        return False
    pyw = python_sin_consola(sys.executable)
    if not pyw:
        return False              # sin pythonw.exe: se sigue con la consola antes que no abrir
    import subprocess
    try:
        subprocess.Popen([str(pyw), str(Path(__file__).resolve()), *sys.argv[1:]], cwd=str(CARPETA_RAIZ),
                         creationflags=0x00000008 | 0x00000200,   # DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP
                         close_fds=True)
    except OSError:
        return False
    return True


def principal():
    import sys
    try:
        _principal(sys)
    except SystemExit:
        raise
    except BaseException:
        registrar_error_inicio()
        raise


def _principal(sys):
    if "--probar" in sys.argv:
        sys.exit(0 if ejecutar_autopruebas() else 1)
    if "--recursos" in sys.argv:
        print(preparar_recursos() or "No se pudieron crear los recursos")
        return
    if reabrir_sin_consola(sys):
        return
    preparar_recursos()
    cargar_fuentes_privadas()
    raiz = tk.Tk()
    raiz.withdraw()           # la ventana principal aparece después de elegir la carpeta
    primer_inicio(raiz)
    raiz.deiconify()
    App(raiz)
    raiz.mainloop()


if __name__ == "__main__":
    principal()
