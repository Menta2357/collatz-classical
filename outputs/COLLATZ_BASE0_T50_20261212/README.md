# Base0 y Base65 · Acceso directo para t ≡ 50 módulo 81

[CollatzResidualBase0T50](CollatzResidualBase0T50.lean) demuestra bajo el nuevo Remaining0 y el mismo Remaining65 que, para u = 508 + 768t con t ≡ 50 módulo 81 y t ≢ 741 módulo 1024, la llegada a 1 de 3u+2 implica la de 27u+20.

La primera instancia tiene t = 50 y u = 38908. El lema `phase_iff` identifica exactamente cuándo el auxiliar c(t) tiene resto 65 módulo 81. El lema `auxiliary` justifica su transferencia usando sólo Remaining65. Se conservan las cinco rutas de [W768](../COLLATZ_BASE0_W768_20261212). La equivalencia entre el [anterior Remaining0](../COLLATZ_BASE0_T29_20261212) y el nuevo requiere explícitamente Remaining65. [El informe](RESULTADO.md) detalla la admisión, los costes y el alcance de las hipótesis. Las dos obligaciones universales siguen abiertas.

## Reproducción

Con Python 3.10 o posterior, ejecute `python3 -IB check.py` desde este directorio. Se comprueban la sustitución afín y los cinco libros. La prueba de las implicaciones lógicas está en Lean. Las paridades de cada prefijo están certificadas en los lemas originales de W768.

Para comprobar también los manifiestos y localizar todas las dependencias, ejecute `python3 -IB verify.py`. Conserve los paquetes hermanos [transferencia cruzada](../COLLATZ_BASE0_T29_20261212), [seis clases módulo 81](../COLLATZ_BASE0_T14_20261212), [reserva ternaria exacta 2](../COLLATZ_BASE0_T11_20261212), [transferencia para t ≡ 8 módulo 9](../COLLATZ_BASE0_T8_20261212), [segundo enlace ternario](../COLLATZ_BASE0_T5_20261212), [primera salida ternaria](../COLLATZ_BASE0_TERNARY81_20261212), [W768](../COLLATZ_BASE0_W768_20261212), [WholeW](../COLLATZ_BASE0_WHOLE_W_20261212), [dominio](../COLLATZ_BASE0_DOMAIN620_20261212), [productor 620](../COLLATZ_BASE0_HISTORICAL620_20261212), [fases](../COLLATZ_BASE0_PHASE103_20261212) y [dependencias](../COLLATZ_FUSIONS_20261212). Añada `--lean` para reconstruir las importaciones en un directorio temporal con Lean 4.21.0 y ejecutar la [auditoría independiente](AuditT50.lean).

El [recibo](RECIBO.txt) registra la compilación original con los padres reutilizados, la reimportación y los axiomas de trece declaraciones. Los objetos binarios originales se identifican mediante sus huellas. Se distribuyen las fuentes.
