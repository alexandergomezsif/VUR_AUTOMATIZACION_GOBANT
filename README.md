# Consulta de valorización en VUR

Aplicativo de escritorio para revisar si una matrícula inmobiliaria tiene, o tuvo, gravamen por
valorización. Revisa en la Ventanilla Única de Registro (VUR) el folio y sus matrículas matriz.

**Gobernación de Antioquia** · Secretaría de Infraestructura · Dirección Administrativa y Financiera
Desarrollado por Alexander Gómez A. · Versión BETA

## Instalación

1. Descargue el ZIP: [VUR_AUTOMATIZACION_GOBANT-main.zip](https://github.com/alexandergomezsif/VUR_AUTOMATIZACION_GOBANT/archive/refs/heads/main.zip).
   También puede usar el botón verde **Code → Download ZIP**.
2. Clic derecho sobre el ZIP → **Extraer todo**.
3. En la carpeta extraída, doble clic en **`Instalar_VUR.bat`**. Si Windows muestra «Windows protegió su PC»,
   pulse **Más información → Ejecutar de todas formas**.
4. Siga las instrucciones en pantalla. El instalador:
   1. pregunta en qué carpeta instalar;
   2. instala Python, si falta, y las librerías;
   3. copia el programa;
   4. crea las carpetas de trabajo y el acceso directo **«Consulta VUR»** en el Escritorio;
   5. ejecuta las pruebas automáticas.
5. Al terminar puede borrar el ZIP y la carpeta extraída.

**Actualizar:** el programa revisa solo, al abrirse y cada 4 horas, si hay una versión nueva en GitHub.
Si la hay, pregunta; al aceptar la descarga, la verifica con las pruebas automáticas, guarda la anterior
en `respaldos` y se reinicia. También se puede buscar a mano con el enlace «buscar actualización» del
pie de la ventana. El instalador, aunque se ejecute desde un ZIP viejo, instala la versión más nueva
entre la del ZIP y la publicada.

**Requisitos:** Windows 10 u 11, Google Chrome, internet, permiso para ejecutar PowerShell y un
usuario propio de VUR.

## Uso

1. Paso 1: **Seleccionar Excel** con la columna de matrículas (por ejemplo `001-123456`).
2. Paso 2: **Iniciar consultas**. Se abre Chrome; usted inicia sesión en VUR y resuelve el captcha.
3. Paso 3: **Guardar Excel**. El archivo trae las hojas «Resultados», «Resumen» y, si hay matrículas
   para revisar, «Para revisión». Esta última reúne lo necesario para revisar sin abrir VUR (resultado,
   folio y nivel de la anotación, ente, texto de la anotación) y tiene columnas para el revisor:
   **Veredicto** (lista Correcto / Incorrecto / Duda) y **Observación**. Con **Comparar** se ve qué
   cambió entre dos consultas del mismo lote.

**Una sola matrícula:** escríbala en **«Consultar una matrícula»** (sobre la tabla), por ejemplo
`035-457`, y pulse Enter. Se consulta siempre en VUR (no en el histórico), con las mismas reglas, y el
resultado se abre en una ventana con el botón **Guardar Excel**. Queda registrada en el histórico.

Antes de consultar VUR, el programa revisa el **histórico**. Si una matrícula se consultó hace menos
de 30 días con confiabilidad ALTA, toma ese resultado (columna *Fuente* = Histórico) y no gasta
cupo de VUR. Para consultarla de nuevo, marque **«Forzar consulta en VUR»**.

### VUR en una pestaña de su Chrome (conector)

Sin el conector, el programa abre VUR en una ventana de Chrome aparte. Con el conector, VUR trabaja en
una pestaña de la ventana de Chrome que usted ya tiene abierta. Se instala una sola vez:

1. En el programa: **Ayuda → Instalar conector de Chrome**. Se abre `chrome://extensions` y la carpeta del conector.
2. Active **Modo de desarrollador** (arriba a la derecha).
3. Pulse **Cargar extensión sin empaquetar** y elija la carpeta
   `%LOCALAPPDATA%\VUR_Valorizacion\conector_chrome`.
4. Abra VUR en una pestaña e inicie sesión. El programa lo detecta solo («Acerca de» muestra el estado).

El conector solo trabaja en páginas de `vur.gov.co` y solo habla con el propio equipo (`127.0.0.1`).
No ejecuta código que le envíen: solo consulta direcciones de VUR y recarga la página de inicio.
Si una actualización trae conector nuevo, el programa avisa: pulse el botón de recargar de
«Conector VUR» en `chrome://extensions` y recargue (F5) las pestañas de VUR.

**Consejos para una conexión estable:** mantenga una sola pestaña de VUR (el indicador avisa si hay
varias) y, en Chrome → Configuración → Rendimiento → Ahorro de memoria, agregue `vur.gov.co` a
«Mantener siempre activos estos sitios», para que Chrome no descarte la pestaña mientras el programa
trabaja. Si una pestaña deja de responder, el programa pasa la consulta a otra pestaña en pocos
segundos (y lo anota en el registro del proceso).

### Traslados de círculo registral

Si VUR muestra el folio como **TRASLADADO**, el resultado es **«TRASLADO DE CÍRCULO REGISTRAL: REVISAR
A FONDO»**, con la matrícula actual cuando está en las listas de traslados (Concordia 004→005,
Betania 005→004, Anzá 035→024, Carmen de Viboral 018→020; Caucasia 037→015 por regla de mismo número). Si la conoce, el
programa también analiza la matrícula actual (columna *Resultado_Matricula_Actual*). Una matrícula
que se abrió por traslado se revisa junto con su folio anterior. Las listas se actualizan con
`python desarrollo/generar_traslados.py "carpeta de los archivos"`; esos archivos no se suben al
repositorio porque traen datos personales.

## Carpetas en el equipo

| Carpeta | Contenido |
|---|---|
| `VUR_valorizacion\vur_valorizacion.py` | El aplicativo completo |
| `consultas\` | Excel de matrículas, resultados y comparaciones |
| `historico\` | Consultas anteriores. `registros\` no se edita; `Historico_consultas.xlsx` es para leer |
| `datos\`, `respaldos\` | Excel de proyectos (solo el desarrollador) y versiones anteriores |
| `%LOCALAPPDATA%\VUR_Valorizacion\` | Perfil de Chrome del programa y recursos (logo, icono, fuentes) |

## Repositorio

| Archivo | Para qué |
|---|---|
| `Instalar_VUR.bat` | Instalador: lo único que usan los profesionales |
| `vur_valorizacion.py` | Todo el aplicativo: código, datos de proyectos por municipio, logo, icono, tipografía Poppins (SIL OFL 1.1) y pruebas |
| `desarrollo/generar_datos_valorizacion.py` | Actualiza los datos de proyectos dentro del aplicativo cuando cambia el Excel |

**Datos personales:** el archivo `.gitignore` impide subir Excel de consultas, el histórico o el perfil
de Chrome, porque contienen datos protegidos por la Ley 1581 de 2012.

### Para el desarrollador

```
python vur_valorizacion.py --probar        # pruebas automáticas: todas deben pasar
python desarrollo/generar_datos_valorizacion.py "ruta\INFORMACION PROYECTOS DE VALORIZACION (1).xlsx"
```
