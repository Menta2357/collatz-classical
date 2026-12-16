# Base0 · Segundo enlace ternario

[CollatzResidualBase0T5](CollatzResidualBase0T5.lean) integra dos clases disjuntas de [las exclusiones previas](../COLLATZ_BASE0_TERNARY81_20261212). Para u = 508 + 768t y t ≡ 5 u 86 módulo 243, salvo t ≡ 741 módulo 1024, demuestra bajo el nuevo Remaining0 que si 3u+2 llega a 1 también lo hace 27u+20.

El primer caso es t = 5, u = 4348. La demostración justifica dos transferencias auxiliares fuera del conjunto retirado. [El informe](RESULTADO.md) detalla las tres rutas adicionales, sus costes y el alcance de la guarda. La equivalencia con la conjetura conserva dos obligaciones abiertas, el nuevo Remaining0 y el mismo Remaining65.

## Reproducción

Con Python 3.10 o posterior, ejecute `python3 -IB check.py` desde este directorio. Se verifican las nuevas rutas afines en ambos sentidos, las paridades y los costes de cada prefijo. La prueba de las implicaciones lógicas está en Lean.

Para comprobar también los manifiestos y localizar todas las dependencias, ejecute `python3 -IB verify.py`. Conserve los paquetes hermanos [primera salida ternaria](../COLLATZ_BASE0_TERNARY81_20261212), [W768](../COLLATZ_BASE0_W768_20261212), [WholeW](../COLLATZ_BASE0_WHOLE_W_20261212), [dominio](../COLLATZ_BASE0_DOMAIN620_20261212), [productor 620](../COLLATZ_BASE0_HISTORICAL620_20261212), [fases](../COLLATZ_BASE0_PHASE103_20261212) y [dependencias](../COLLATZ_FUSIONS_20261212). Añada `--lean` para reconstruir las importaciones en un directorio temporal con Lean 4.21.0 y ejecutar la [auditoría independiente](AuditT5.lean).

El [recibo](RECIBO.txt) registra la compilación original con los padres reutilizados, la reimportación y los axiomas de trece declaraciones. Los objetos binarios originales se identifican mediante sus huellas. Se distribuyen las fuentes.
