# Base0 · Transferencia para todos los índices 63484 + 73728t

[El teorema whole](CollatzResidualBase0WholeW.lean) establece la transferencia para todos los parámetros naturales t bajo la hipótesis `Outside`. El [argumento](RESULTADO.md) usa tres índices exteriores mayores que el original. Las cinco rutas físicas conservan los extremos y se verifican por separado.

La [clasificación anterior](../COLLATZ_BASE0_DOMAIN620_20261212) separaba `Remaining0` en `Outside` y `LowOrders`. Aquí `remaining_iff` prueba que la segunda obligación se deduce de la primera. En `convergence_iff_remaining` siguen abiertas `Outside` y `CollatzResidualP2H0.Remaining65`. La prueba es una reducción condicional.

## Reproducción

Con Python 3.10 o posterior, ejecute `python3 -IB check.py` desde este directorio. Se verifican las cinco rutas afines en ambos sentidos, las paridades y los costes de cada prefijo. La prueba de las implicaciones lógicas está en Lean.

Para comprobar también los manifiestos y localizar todas las dependencias, ejecute `python3 -IB verify.py`. Conserve los paquetes hermanos de [dominio](../COLLATZ_BASE0_DOMAIN620_20261212), [productor 620](../COLLATZ_BASE0_HISTORICAL620_20261212), [fases](../COLLATZ_BASE0_PHASE103_20261212) y [dependencias](../COLLATZ_FUSIONS_20261212). Para una reconstrucción independiente con Lean 4.21.0 en un directorio temporal, añada la opción `--lean`.

El [recibo original](RECIBO.txt) recoge la compilación, la [reimportación por separado](AuditWholeW.lean) y los axiomas de diez declaraciones. Se reutilizaron los objetos de los módulos previos. Sus huellas documentan el entorno original y se distribuyen únicamente las fuentes.
