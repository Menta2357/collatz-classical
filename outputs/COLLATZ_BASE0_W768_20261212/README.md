# Base0 · Ampliación de WholeW

[El módulo Lean](CollatzResidualBase0W768.lean) establece la transferencia para u = 508 + 768t bajo el nuevo residual de Base0 cuando t ≢ 2 módulo 3 y t ≢ 741 módulo 1024. La transferencia en u afirma que si 3u+2 llega a 1, también lo hace 27u+20.

El teorema `exact_domain` caracteriza la admisión directa de los tres auxiliares para las cinco rutas concretas de [WholeW](../COLLATZ_BASE0_WHOLE_W_20261212). Las dos condiciones cubren 2046 de los 3072 restos de t en un período, incluidos los 32 de la familia anterior. Esta cuenta se refiere al parámetro. La [demostración](RESULTADO.md) detalla las rutas, las obligaciones lógicas y el alcance de la equivalencia. Siguen abiertos el nuevo Remaining0 y el mismo Remaining65.

## Reproducción

Desde este directorio y con Python 3.10 o posterior, ejecute `python3 -IB check.py` para reproducir los cinco recorridos en ambos sentidos, las paridades, los costes y las identidades aritméticas. La admisión y la equivalencia se prueban en Lean.

Para comprobar los manifiestos y localizar las fuentes necesarias, ejecute `python3 -IB verify.py`. Conserve los paquetes hermanos de [WholeW](../COLLATZ_BASE0_WHOLE_W_20261212), [dominio](../COLLATZ_BASE0_DOMAIN620_20261212), [productor 620](../COLLATZ_BASE0_HISTORICAL620_20261212), [fases](../COLLATZ_BASE0_PHASE103_20261212) y [dependencias](../COLLATZ_FUSIONS_20261212). Añada `--lean` para reconstruir las importaciones en un directorio temporal con Lean 4.21.0 y ejecutar la [auditoría independiente](AuditW768.lean).

El [recibo](RECIBO.txt) registra la compilación original con los padres reutilizados, la reimportación y los axiomas de quince declaraciones. Los objetos binarios originales se identifican mediante sus huellas. Se distribuyen las fuentes.
