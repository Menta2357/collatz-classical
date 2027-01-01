# Base0 · Doce pares de recorridos para la fase 29

[CollatzResidualBase0T68](CollatzResidualBase0T68.lean) demuestra la transferencia para u = 508 + 768t cuando t ≡ 68 módulo 81 y t ≢ 741 módulo 1024, bajo el nuevo Remaining0. La primera instancia tiene t = 68 y u = 52732. La transferencia significa que si 3u+2 llega a 1, también llega 27u+20.

El lema `phase29` cubre cualquier índice x ≡ 2 módulo 32 con x ≡ 29 módulo 81. Usa el corte b = (x−2)/4 y selecciona otro auxiliar admisible mediante [ElevenBridges29.coverage](../COLLATZ_FUSIONS_20261212/lean/ElevenBridges29.lean). [El informe](RESULTADO.md) detalla las condiciones de admisión, los costes y la aplicación a los recorridos de [W768](../COLLATZ_BASE0_W768_20261212).

El lema `remaining_iff` prueba que el [Remaining0 anterior](../COLLATZ_BASE0_T56_20261212) equivale al nuevo. La equivalencia de la convergencia universal con las dos obligaciones mantiene Remaining65 intacto. Ambas obligaciones universales siguen abiertas.

## Reproducción

Con Python 3.10 o posterior, ejecute `python3 -IB check.py` desde este directorio. Se verifican los dos recorridos de entrada y los doce pares de caminos en ambos sentidos, con paridades y costes físicos. Lean acredita la selección, la admisión y las implicaciones lógicas.

Para comprobar también los manifiestos y localizar todas las dependencias, ejecute `python3 -IB verify.py`. Conserve los paquetes hermanos [reserva ternaria cuatro](../COLLATZ_BASE0_T56_20261212), [acceso directo a Base65](../COLLATZ_BASE0_T50_20261212), [transferencia cruzada](../COLLATZ_BASE0_T29_20261212), [seis clases módulo 81](../COLLATZ_BASE0_T14_20261212), [reserva ternaria exacta 2](../COLLATZ_BASE0_T11_20261212), [transferencia para t ≡ 8 módulo 9](../COLLATZ_BASE0_T8_20261212), [segundo enlace ternario](../COLLATZ_BASE0_T5_20261212), [primera salida ternaria](../COLLATZ_BASE0_TERNARY81_20261212), [W768](../COLLATZ_BASE0_W768_20261212), [WholeW](../COLLATZ_BASE0_WHOLE_W_20261212), [dominio](../COLLATZ_BASE0_DOMAIN620_20261212), [productor 620](../COLLATZ_BASE0_HISTORICAL620_20261212), [fases](../COLLATZ_BASE0_PHASE103_20261212) y [dependencias](../COLLATZ_FUSIONS_20261212). Añada `--lean` para reconstruir las importaciones en un directorio temporal con Lean 4.21.0 y ejecutar la [auditoría independiente](AuditT68.lean).

El [recibo](RECIBO.txt) registra la compilación original con los padres reutilizados, la reimportación y los axiomas de veintiocho declaraciones. Los objetos binarios originales se identifican mediante sus huellas. Se distribuyen las fuentes.
