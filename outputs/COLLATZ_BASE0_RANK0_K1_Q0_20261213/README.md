# Rank0 · fase 103 y primer corte K1

La [equivalencia vigente de esta entrega](lean/CollatzResidualBase0Rank0K1Q0.lean#L21) conserva las guardas impares de Rank0 y las cinco exclusiones del [cilindro 45](../COLLATZ_ODD_RESIDUAL_20261213). Añade tres exclusiones sucesivas a la obligación `Transfer i`, donde `Transfer i = (Converges (X i) → Converges (Y i))`, `X(i)=3*i+2` y `Y(i)=27*i+20`.

| Etapa | Índices retirados |
|---|---|
| [Fase 103](lean/CollatzResidualBase0Rank0Phase103.lean) | `103+128*j` dentro de las guardas vigentes. |
| [Primer corte K1](lean/CollatzResidualBase0Rank0K1.lean) | `3249+3456*q` para `q % 3 ≠ 0`. |
| [Complemento inicial K1](lean/CollatzResidualBase0Rank0K1Q0.lean) | `3249+679477248*z`, correspondiente a `q=196608*z`. |

Los [libros del primer corte](lean/Base0K1FirstCut.lean) utilizan la fuente menor `1925+2048*q`. Su elegibilidad ternaria exige `q % 3 ≠ 0`. Los [libros del complemento](lean/Base0K1Q0.lean) utilizan `405+84934656*z` y certifican `fresh3249` en la integración. `pending13617` prueba que 13617 sigue en el dominio residual. La premisa universal permanece abierta.

## Verificación reproducible

Desde la raíz del repositorio, con Python 3.10 o posterior:

```sh
python3 -IB outputs/COLLATZ_BASE0_RANK0_K1_Q0_20261213/verify.py
```

El verificador comprueba el [manifiesto](SHA256SUMS), las [fuentes fijadas](dependencies.json), los [recibos](receipts.json) y las [cinco auditorías independientes](audit). Reproduce los [once libros afines](data/books.json) y coteja sus firmas `Path`, paridades, relojes, impares y aditivos. Lean 4.21.0 acredita las transferencias y su integración. La opción `--lean` ofrece una reconstrucción independiente con Lean 4.21.0 en un directorio temporal.
