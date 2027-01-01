# Rank0 · dos ramas certificadas de K1 L15

[Base0K1L15](lean/Base0K1L15.lean) parte de `a=3249+3456*q`, con `q % 3 = 0`, `H ≥ 18`, `d` impar, `687+729*q = 2^H*d` y `2*M+1 = 3^(H-7)*d`. Se toma `M=3985+32768*t` con `t` impar. La identidad `2187*M+1093=2^15*e`, con `e=266+2187*t` impar, fija la valoración exacta `L=15`. Se exige además `e+1=2^h*δ` con `h≥1` y `δ` impar. Escribimos `R=3^h*δ`.

| Rama de `Branch` | Resultado al reloj abreviado `H+h+25` desde los originales |
|---|---|
| `R % 4 = 3` | `sameDirect` certifica que las dos órbitas se encuentran. `transferDirect` obtiene la transferencia directa. |
| `R % 4 = 1` con `b=(R-9)/12`, `b % 4 = 3`, `b % 32 ≠ 15` y `b % 128 ∉ {103,127}` | Los dos brazos llegan a `X(b)` y `Y(b)`. `transferReturn` usa la transferencia de `b` desde la premisa exterior recortada o desde `Direct27`. |

[CollatzResidualBase0Rank0K1L15.convergence_iff_exterior](lean/CollatzResidualBase0Rank0K1L15.lean#L21) conserva las guardas anteriores de [DIRECT17](../COLLATZ_BASE0_RANK0_DIRECT17_20261213) y añade la exclusión de los índices certificados por `Good`. Los testigos `fresh106066481609150001` y `fresh160927713788661297` acreditan una incorporación en cada rama. `pending34353` conserva 34353 en el dominio residual. El resto de L15 y la premisa universal siguen abiertos.

## Verificación reproducible

Desde la raíz del repositorio, con Python 3.10 o posterior:

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_K1_L15_20261213/verify.py
```

El verificador comprueba las [huellas del paquete](SHA256SUMS), las [fuentes fijadas](dependencies.json), los [recibos](receipts.json) y las [dos auditorías independientes](audit). Reproduce los dos libros afines de 15 pasos, los cuatro conectores de dos pasos y los [dos testigos concretos](data/controls.json) desde ambos originales. La cobertura para parámetros variables y su integración están probadas en Lean 4.21.0.

La opción `--lean` ofrece una reconstrucción independiente con Lean 4.21.0 en un directorio temporal.
