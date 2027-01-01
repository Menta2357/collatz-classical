# Base0 impar · integración de cinco progresiones

`Transfer i` significa `Converges (3*i+2) → Converges (27*i+20)`. La [equivalencia de Rank0](../COLLATZ_BASE0_RANKS_20261213/lean/CollatzResidualBase0Rank0.lean#L131) deja pendientes las transferencias impares con `Eligible0 i`, `i % 32 ≠ 15` y `¬ Base0Direct27.Direct i`.

[CollatzResidualBase0Rank0Cylinder45.convergence_iff_remaining](lean/CollatzResidualBase0Rank0Cylinder45.lean#L54) conserva esas guardas y retira cinco progresiones del original `45+196608*t`. La restauración recurre por inducción fuerte sobre el índice original. El lema `excluded_fresh` prueba que cada familia retirada satisfacía las guardas anteriores. Los residuos 1, 3, 4, 6 y 5 módulo 8 separan las cinco familias de parámetros.

| Parámetro `t`, con `j : Nat` | Residuo módulo 8 |
|---|---:|
| `7113+2^48*j` | 1 |
| `3+2^109*j` | 3 |
| `4+2^60*j` | 4 |
| `2^40*(j+1)-2` | 6 |
| `2^71*(j+1)-163` | 5 |

Las transferencias auxiliares proceden de las hojas publicadas del [retorno impar](../COLLATZ_BASE0_CYLINDER45_20261213), [los cortes 3 y 4](../COLLATZ_BASE0_CUTS34_20261213) y [el ancla −2 y el cruce −163](../COLLATZ_BASE0_ANCHOR_TRANSPORT_20261213). La obligación residual sigue abierta.

## Verificación reproducible

Desde la raíz del repositorio, con Python 3.10 o posterior:

```sh
python3 -IB outputs/COLLATZ_ODD_RESIDUAL_20261213/verify.py
```

El verificador comprueba las [huellas del paquete](SHA256SUMS), las [fuentes fijadas](dependencies.json), el [recibo](receipts.json), la [auditoría independiente](audit) y las cinco [progresiones](data/cylinder45.json). El cotejo aritmético comprueba las guardas y la disjunción de los parámetros. La equivalencia está en la hoja Lean.

La opción `--lean` ofrece una reconstrucción independiente con Lean 4.21.0 en un directorio temporal.

## Equivalencias por etiquetas impares

[LabelsOdd.collatz_iff_exterior](lean/LabelsOdd.lean) equivale a la convergencia de `Y(a)=27*a+20` para todas las etiquetas `a` impares con `a % 32 ≠ 13`. La fase 13 módulo 32 llega físicamente a una etiqueta impar menor, con el libro `OOEE`. Esta formulación por etiquetas y el residual de transferencias de Rank0 son dos equivalencias distintas.

[LabelsOdd.collatz_iff_hybrid](lean/LabelsOdd.lean) conserva el dominio exterior de etiquetas impares. Para `a % 27 = 12` o `23` pide `Transfer a` cuando `Direct` no está acreditado. En las demás fases pide `Converges (Y a)`. Los tres libros físicos del módulo y el testigo finito módulo 81 se cotejan en el verificador portátil. Las obligaciones de ambas equivalencias siguen abiertas.
