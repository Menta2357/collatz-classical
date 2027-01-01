# Rank0 · DIRECT17

[Base0K1Direct17.sameTerminalH](lean/Base0K1Direct17.lean#L310) prueba un encuentro directo de `X(a)=3*a+2` y `Y(a)=27*a+20` desde los dos originales. El reloj abreviado común es `H+25`. Las hipótesis son:

- `a=3249+3456*q` y `q % 3 = 0`.
- `H ≥ 18`, `d` impar y `687+729*q = 2^H*d`.
- `2*M+1 = 3^(H-7)*d` y `M % 131072 ∈ {3985, 23689, 84687, 28191}`.

Ambos brazos llegan al corte intermedio en `H+8` pasos y usan después sendos sufijos de longitud 17. `transferFamilyH` obtiene `Transfer a` a partir del encuentro, sin hipótesis residuales ni convergencia auxiliar. La longitud de sufijo `L=16` aporta cero cobertura a esta entrega.

[CollatzResidualBase0Rank0K1Direct17.convergence_iff_exterior](lean/CollatzResidualBase0Rank0K1Direct17.lean#L21) conserva las guardas de la [etapa Q6](../COLLATZ_BASE0_RANK0_K1_Q3_Q6_20261213) y excluye sólo las familias certificadas por `DIRECT17`. El teorema `fresh440797575220785` acredita un índice nuevo. `pending34353` acredita que 34353 permanece en el dominio residual. El complemento de las cuatro guardas y la premisa universal siguen abiertos.

## Verificación reproducible

Desde la raíz del repositorio, con Python 3.10 o posterior:

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_DIRECT17_20261213/verify.py
```

El verificador comprueba las [huellas del paquete](SHA256SUMS), las [fuentes fijadas](dependencies.json), los [recibos](receipts.json) y las [dos auditorías independientes](audit). Reproduce las ocho ramas afines de los cuatro sufijos y [cuatro controles completos](data/controls.json) con `H=18`. El teorema para todo `H≥18` y las hipótesis anteriores está en Lean.

La opción `--lean` ofrece una reconstrucción independiente con Lean 4.21.0 en un directorio temporal.
