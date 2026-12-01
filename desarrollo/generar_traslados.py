"""Regenera la lista de traslados de círculo registral del aplicativo y el libro de consulta.

Uso:
    python desarrollo/generar_traslados.py "carpeta con los archivos de traslados"

Lee los archivos que entregó el área (Concordia, Betania, Anzá, Carmen de Viboral; ver nombres abajo), escribe en esa
misma carpeta «Traslados_circulos_registrales.xlsx» (un libro, una hoja por traslado, mismas columnas)
y reemplaza el bloque TRASLADOS_COMPRIMIDO de vur_valorizacion.py.
Los archivos fuente NO se suben al repositorio: el de Anzá trae nombres y documentos de propietarios
(Ley 1581 de 2012). El libro y el aplicativo solo guardan matrícula anterior -> matrícula actual.
Requiere: pip install xlrd openpyxl
"""
import base64
import collections
import datetime
import json
import re
import sys
import textwrap
import zlib
from pathlib import Path

import xlrd

if len(sys.argv) != 2:
    sys.exit(__doc__)
D = str(Path(sys.argv[1]).resolve()) + "/"
OUT = D


def norm(m):
    m = str(m).strip()
    g = re.fullmatch(r"(\d{3}|\d{2}N)-0*(\d+)", m)
    return (g.group(1), int(g.group(2))) if g else None


def fmt(p):
    return f"{p[0]}-{p[1]:07d}"


def fecha_corta(t):
    t = str(t).strip()
    try:
        return datetime.datetime.strptime(t, "%d/%m/%y").date()
    except ValueError:
        return None


def lista_simple(archivo, municipio):
    s = xlrd.open_workbook(D + archivo).sheet_by_index(0)
    filas, raras = [], collections.Counter()
    for r in range(1, s.nrows):
        v = s.row_values(r)
        o, d = norm(v[0]), norm(v[1])
        if not o or not d:
            continue
        obs = ""
        if o[0] == d[0]:
            obs = "Mismo círculo en origen y destino (renumeración dentro del círculo según la fuente)"
            raras["mismo"] += 1
        filas.append(dict(ant=o, act=d, fecha=fecha_corta(v[2]), tipo=str(v[3]).strip(), municipio=municipio,
                          norma="", obs=obs, fuente=archivo))
    return filas, raras


def lista_numerica(archivo, c_origen, c_destino, municipio):
    """Formato "MATRICULA DESTINO | MATRICULA ORIGEN | FICHA | RADICADO" con solo números (sin círculo):
    los círculos salen del nombre del archivo."""
    s = xlrd.open_workbook(D + archivo).sheet_by_index(0)
    encabezado = [str(x).strip().upper() for x in s.row_values(0)]
    if encabezado[:2] != ["MATRICULA DESTINO", "MATRICULA ORIGEN"]:
        sys.exit(f"{archivo}: no tiene el formato esperado (MATRICULA DESTINO, MATRICULA ORIGEN): {encabezado}")
    filas = []
    for r in range(1, s.nrows):
        v = s.row_values(r)
        if not isinstance(v[0], float) or not isinstance(v[1], float):
            continue
        extra = "; ".join(f"{n}: {int(x) if isinstance(x, float) else x}" for n, x in (("Ficha", v[2]), ("Radicado", v[3])) if str(x).strip())
        filas.append(dict(ant=(c_origen, int(v[1])), act=(c_destino, int(v[0])), fecha=None, tipo="CAMBIO DE CÍRCULO",
                          municipio=municipio, norma="", obs=extra, fuente=archivo))
    return filas


carmen = lista_numerica("TRASLADO CARMEN DE VIBORAL 018 - RIONEGRO 020.xls", "018", "020", "CARMEN DE VIBORAL")
conc, rc = lista_simple("TRASLADO CONCORDIA 004 - CIUDAD BOLIVAR 005.xls", "CONCORDIA")
bet, rb = lista_simple("TRASLADO BETANIA 004 - CIUDAD BOLIVAR 005.xls", "BETANIA")

s = xlrd.open_workbook(D + "TRASLADO ANZ#U00c1 035 - SANTA FE DE ANTIOQUIA 024.xls").sheet_by_name("Export Worksheet")
anza, vistos, excluidas = [], set(), collections.Counter()
for r in range(5, s.nrows):
    v = s.row_values(r)
    c_ant = str(v[0]).strip()
    if not re.fullmatch(r"\d{3}", c_ant):
        continue
    if c_ant != "035":
        excluidas["otro círculo"] += 1
        continue
    clave = (v[1], v[3])
    if clave in vistos:
        continue
    vistos.add(clave)
    o, d = norm(v[1]), norm(v[3])
    if d and o and d == o:
        continue   # fila sin traslado (la fuente repite la matrícula anterior como actual)
    obs = ""
    if not d or d[1] == 0:
        obs = f"Matrícula actual incompleta en la fuente ('{v[3]}'): buscarla en VUR"
        d = None
    fr = v[7]
    fecha_reg = (datetime.date(1899, 12, 30) + datetime.timedelta(days=int(fr))) if isinstance(fr, float) and fr > 0 else None
    anza.append(dict(ant=o, act=d, act_txt=str(v[3]).strip(), fecha=None, tipo="CAMBIO DE CIRCUNSCRIPCIÓN",
                     municipio="ANZÁ", norma="Decreto 1913 de 2006 (nota de la fuente)", obs=obs,
                     fuente="TRASLADO ANZÁ 035 - SANTA FE DE ANTIOQUIA 024.xls (hoja Export Worksheet)",
                     extra=f"Registro del predio en la fuente: {fecha_reg:%d/%m/%Y}" if fecha_reg else ""))

# duplicados de matrícula anterior con destinos distintos
dup = collections.defaultdict(set)
for f in conc + bet + anza + carmen:
    if f["ant"]:
        dup[fmt(f["ant"])].add(fmt(f["act"]) if f["act"] else "?")
for k in dup:
    if len(dup[k]) > 1:
        dup[k].discard("?")   # una fila incompleta y otra con destino: vale el destino
conflictos = {k: sorted(v) for k, v in dup.items() if len(v) > 1}
print(json.dumps({"carmen": len(carmen), "concordia": len(conc), "betania": len(bet), "anza": len(anza), "excluidas_anza": excluidas,
                  "raras_betania": rb, "raras_concordia": rc, "anza_sin_destino": sum(1 for f in anza if not f["act"]),
                  "conflictos": len(conflictos), "ej_conflictos": list(conflictos.items())[:5]}, default=str, indent=1))

from openpyxl import Workbook
from openpyxl.styles import Alignment, Font, PatternFill
from openpyxl.utils import get_column_letter

COLS = [("Matrícula anterior", 18), ("Círculo anterior", 10), ("Matrícula actual", 18), ("Círculo actual", 10),
        ("Fecha del traslado", 13), ("Tipo de traslado", 24), ("Municipio", 14), ("Norma o soporte", 34),
        ("Observación", 55), ("Archivo fuente", 46)]
VERDE = "1F5C3A"
wb = Workbook()
res = wb.active
res.title = "Resumen"


def encabezado(ws, fila, titulos):
    for i, (t, ancho) in enumerate(titulos, 1):
        c = ws.cell(row=fila, column=i, value=t)
        c.font = Font(bold=True, color="FFFFFF")
        c.fill = PatternFill("solid", fgColor=VERDE)
        c.alignment = Alignment(wrap_text=True, vertical="center")
        ws.column_dimensions[get_column_letter(i)].width = ancho


def hoja(nombre, titulo, filas):
    ws = wb.create_sheet(nombre)
    ws["A1"] = titulo
    ws["A1"].font = Font(bold=True, size=13, color=VERDE)
    encabezado(ws, 3, COLS)
    for f in filas:
        obs = "; ".join(x for x in (f["obs"], f.get("extra", "")) if x)
        if f["ant"] and fmt(f["ant"]) in conflictos:
            obs = "; ".join(x for x in (obs, "La fuente asigna más de un destino: " + ", ".join(conflictos[fmt(f["ant"])])) if x)
        ws.append([fmt(f["ant"]) if f["ant"] else "", f["ant"][0] if f["ant"] else "",
                   fmt(f["act"]) if f["act"] else f.get("act_txt", ""), f["act"][0] if f["act"] else "",
                   f["fecha"], f["tipo"], f["municipio"], f["norma"], obs, f["fuente"]])
    for (c,) in ws.iter_rows(min_row=4, min_col=5, max_col=5):
        c.number_format = "DD/MM/YYYY"
    ws.freeze_panes = "A4"
    ws.auto_filter.ref = f"A3:{get_column_letter(len(COLS))}{max(ws.max_row, 4)}"
    return ws


hoja("Concordia 004-005", "Traslado CONCORDIA: círculo 004 → círculo 005 (Ciudad Bolívar)", conc)
hoja("Betania 005-004", "Traslado BETANIA: círculo 005 (Ciudad Bolívar) → círculo 004", bet)
hoja("Anza 035-024", "Traslado ANZÁ: círculo 035 → círculo 024 (Santa Fe de Antioquia)", anza)
ws = hoja("Caucasia 037-015", "Traslado CAUCASIA: círculo 037 → círculo 015 (Caucasia) — REGLA, SIN LISTA", [])
ws["A5"] = "Regla de la fuente (Word): «Caucasia (015) cambió de círculo registral por Yarumal (037) el resto de la matrícula queda igual.»"
ws["A6"] = "Cómo se aplica: 037-NNNNNNN → 015-NNNNNNN (mismo número). Ejemplo: 037-0012345 → 015-0012345."
ws["A7"] = "Solo para predios de Caucasia: el círculo 037 sigue existiendo para sus demás municipios."
hoja("Carmen Viboral 018-020", "Traslado CARMEN DE VIBORAL: círculo 018 (Marinilla) → círculo 020 (Rionegro)", carmen)

res["A1"] = "Traslados de círculo registral"
res["A1"].font = Font(bold=True, size=14, color=VERDE)
encabezado(res, 3, [("Traslado (hoja)", 26), ("Círculo anterior", 11), ("Círculo actual", 11), ("Matrículas", 11),
                    ("Fechas del traslado", 24), ("Tipo", 24), ("Norma o soporte", 36), ("Estado de la información", 80)])


def txt_rango(fl):
    fs = [f["fecha"] for f in fl if f["fecha"]]
    return f"{min(fs):%d/%m/%Y} a {max(fs):%d/%m/%Y}" if fs else "No indicada en la fuente"


res.append(["Concordia 004-005", "004", "005", len(conc), txt_rango(conc), "MASIVO", "", "Lista completa"])
res.append(["Betania 005-004", "005", "004", len(bet), txt_rango(bet), "MASIVO", "",
            f"Lista completa. {rb['mismo']} filas con el mismo círculo (004→004), marcadas en Observación. "
            "Ojo: el nombre del archivo dice «004 - 005» pero los datos van de 005 a 004"])
res.append(["Anza 035-024", "035", "024", len(anza), "No indicada en la fuente", "Cambio de circunscripción",
            "Decreto 1913 de 2006 (nota de la fuente)",
            "La fuente es una base catastral (una fila por propietario, con nombres y documentos): se dejó una fila por "
            f"matrícula y sin datos personales. {sum(1 for f in anza if not f['act'])} con matrícula actual incompleta. "
            f"Se excluyeron {sum(excluidas.values())} filas de otros círculos que no son traslados"])
res.append(["Caucasia 037-015", "037", "015", "Regla", "No indicada", "Mismo número", "",
            "Sin lista: «el resto de la matrícula queda igual»"])
res.append(["Carmen Viboral 018-020", "018", "020", len(carmen), "No indicada en la fuente", "Cambio de círculo", "",
            "Lista completa. La fuente trae solo números (sin círculo); los círculos 018 y 020 salen del nombre del "
            "archivo. Corrige el archivo recibido antes, que era una copia del de Concordia"])
for row in res.iter_rows(min_row=4, max_row=8):
    for c in row:
        c.alignment = Alignment(wrap_text=True, vertical="top")
res["A10"] = "Cómo usar: buscar la matrícula (Ctrl+B) en la hoja del traslado. «Matrícula actual» es la que se consulta hoy en VUR."
res["A11"] = "Las matrículas van con 7 dígitos (035-0002472), igual que en el aplicativo de valorización."
wb.save(OUT + "Traslados_circulos_registrales.xlsx")

mapa = {}
for f in conc + bet + anza + carmen:
    if f["ant"]:
        k = fmt(f["ant"])
        destino = " o ".join(conflictos[k]) if k in conflictos else (fmt(f["act"]) if f["act"] else "")
        mapa[k] = [destino, f["fecha"].strftime("%d/%m/%Y") if f["fecha"] else "", f["municipio"]]


PROGRAMA = Path(__file__).resolve().parent.parent / "vur_valorizacion.py"
texto = PROGRAMA.read_text(encoding="utf-8")
inicio, fin = texto.index("TRASLADOS_COMPRIMIDO = \"\"\"\n"), texto.index("# ==== FIN TRASLADOS ====")
bloque = "\n".join(textwrap.wrap(base64.b64encode(zlib.compress(json.dumps(mapa, ensure_ascii=False).encode(), 9)).decode(), 100))
texto = texto[:inicio] + 'TRASLADOS_COMPRIMIDO = """\n' + bloque + '\n"""\n' + texto[fin:]
PROGRAMA.write_text(texto, encoding="utf-8")
print(f"Listo: {len(mapa)} matrículas en {PROGRAMA.name} y libro en {OUT}Traslados_circulos_registrales.xlsx")
