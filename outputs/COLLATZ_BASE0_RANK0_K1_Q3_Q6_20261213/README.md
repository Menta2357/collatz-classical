# Rank0 · familias K1 Q3 y Q6

La [equivalencia Lean de esta entrega](lean/CollatzResidualBase0Rank0K1Q6.lean#L21) conserva las guardas del [residual K1 Q0](../COLLATZ_BASE0_RANK0_K1_Q0_20261213), y retira dos familias adicionales de `a=3249+3456*q`. La obligación de transferencia es `Converges (3*a+2) → Converges (27*a+20)`.

| Etapa | Parámetro `q` | Familia de índices `a` |
|---|---|---|
| [Q3](lean/CollatzResidualBase0Rank0K1Q3.lean) | `3+3*2^64*z` | `13617+191255842556220631154688*z` |
| [Q6](lean/CollatzResidualBase0Rank0K1Q6.lean) | `6+3*2^52*z` | `23985+46693320936577302528*z` |

Cada [hoja física](lean) obtiene la transferencia bajo su nueva premisa exterior. Enlaza las órbitas de `X(a)` y `Y(a)` con las de una fuente impar elegible `u<a` cuya transferencia se obtiene de esa premisa o de `Direct27`. Las hojas de integración componen las dos reducciones. `pending34353` acredita que 34353 sigue en el dominio residual. La premisa universal permanece abierta.

## Verificación reproducible

Desde la raíz del repositorio, con Python 3.10 o posterior:

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_K1_Q3_Q6_20261213/verify.py
```

El verificador comprueba las [huellas del paquete](SHA256SUMS), las [fuentes fijadas](dependencies.json), los [recibos](receipts.json) y las [cuatro auditorías independientes](audit). Reproduce los [ocho libros afines](data/books.json) y coteja sus firmas `Path`, relojes, impares, aditivos y ambos coeficientes. Lean 4.21.0 acredita las transferencias y sus equivalencias integradas.

La opción `--lean` ofrece una reconstrucción independiente con Lean 4.21.0 en un directorio temporal.
