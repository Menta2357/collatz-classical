# Base0 · Reserva ternaria exacta 2

[CollatzResidualBase0T11](CollatzResidualBase0T11.lean) demuestra bajo el nuevo Remaining0 que, si x ≡ 2 módulo 32 y ν₃(x+1) = 2, la llegada a 1 de 3x+2 implica la de 27x+20.

Al aplicar esta regla al auxiliar c del índice u = 508 + 768t, se retiran t ≡ 11 o 20 módulo 27, salvo t ≡ 741 módulo 1024. La primera instancia tiene t = 11 y u = 8956. La exclusión es disjunta de [las anteriores](../COLLATZ_BASE0_T8_20261212). [El informe](RESULTADO.md) detalla los tres recorridos, sus costes y el alcance de las hipótesis. La equivalencia con la conjetura conserva dos obligaciones abiertas, el nuevo Remaining0 y el mismo Remaining65.

## Reproducción

Con Python 3.10 o posterior, ejecute `python3 -IB check.py` desde este directorio. Se verifican las nuevas rutas afines en ambos sentidos, las paridades y los costes de cada prefijo. La prueba de las implicaciones lógicas está en Lean.

Para comprobar también los manifiestos y localizar todas las dependencias, ejecute `python3 -IB verify.py`. Conserve los paquetes hermanos [transferencia para t ≡ 8 módulo 9](../COLLATZ_BASE0_T8_20261212), [segundo enlace ternario](../COLLATZ_BASE0_T5_20261212), [primera salida ternaria](../COLLATZ_BASE0_TERNARY81_20261212), [W768](../COLLATZ_BASE0_W768_20261212), [WholeW](../COLLATZ_BASE0_WHOLE_W_20261212), [dominio](../COLLATZ_BASE0_DOMAIN620_20261212), [productor 620](../COLLATZ_BASE0_HISTORICAL620_20261212), [fases](../COLLATZ_BASE0_PHASE103_20261212) y [dependencias](../COLLATZ_FUSIONS_20261212). Añada `--lean` para reconstruir las importaciones en un directorio temporal con Lean 4.21.0 y ejecutar la [auditoría independiente](AuditT11.lean).

El [recibo](RECIBO.txt) registra la compilación original con los padres reutilizados, la reimportación y los axiomas de quince declaraciones. Los objetos binarios originales se identifican mediante sus huellas. Se distribuyen las fuentes.
