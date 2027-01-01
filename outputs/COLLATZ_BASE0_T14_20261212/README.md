# Base0 · Tres enlaces para seis clases módulo 81

[CollatzResidualBase0T14](CollatzResidualBase0T14.lean) demuestra bajo el nuevo Remaining0 que para u = 508 + 768t la llegada a 1 de 3u+2 implica la de 27u+20 cuando t ≡ 14, 23, 32, 41, 59 o 77 módulo 81, salvo t ≡ 741 módulo 1024.

La primera instancia tiene t = 14 y u = 11260. El lema `support32` demuestra que los índices retirados tienen resto 28 módulo 32. Esto permite justificar el uso de un auxiliar de resto 12 que coincidía con ellos módulo 8. La exclusión es disjunta de [las anteriores](../COLLATZ_BASE0_T11_20261212). [El informe](RESULTADO.md) detalla los siete recorridos, sus costes y el alcance de las hipótesis. La equivalencia con la conjetura conserva dos obligaciones abiertas, el nuevo Remaining0 y el mismo Remaining65.

## Reproducción

Con Python 3.10 o posterior, ejecute `python3 -IB check.py` desde este directorio. Se verifican las nuevas rutas afines en ambos sentidos, las paridades y los costes de cada prefijo. La prueba de las implicaciones lógicas está en Lean.

Para comprobar también los manifiestos y localizar todas las dependencias, ejecute `python3 -IB verify.py`. Conserve los paquetes hermanos [reserva ternaria exacta 2](../COLLATZ_BASE0_T11_20261212), [transferencia para t ≡ 8 módulo 9](../COLLATZ_BASE0_T8_20261212), [segundo enlace ternario](../COLLATZ_BASE0_T5_20261212), [primera salida ternaria](../COLLATZ_BASE0_TERNARY81_20261212), [W768](../COLLATZ_BASE0_W768_20261212), [WholeW](../COLLATZ_BASE0_WHOLE_W_20261212), [dominio](../COLLATZ_BASE0_DOMAIN620_20261212), [productor 620](../COLLATZ_BASE0_HISTORICAL620_20261212), [fases](../COLLATZ_BASE0_PHASE103_20261212) y [dependencias](../COLLATZ_FUSIONS_20261212). Añada `--lean` para reconstruir las importaciones en un directorio temporal con Lean 4.21.0 y ejecutar la [auditoría independiente](AuditT14.lean).

El [recibo](RECIBO.txt) registra la compilación original con los padres reutilizados, la reimportación y los axiomas de dieciocho declaraciones. Los objetos binarios originales se identifican mediante sus huellas. Se distribuyen las fuentes.
