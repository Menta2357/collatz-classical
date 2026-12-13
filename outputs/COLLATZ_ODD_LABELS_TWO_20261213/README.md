# Etiquetas impares · nueve rutas adicionales

[LabelsOddTwo.collatz_iff_expanded](lean/LabelsOddTwo.lean) establece que la convergencia universal equivale a `ExpandedOdd`. Para las etiquetas impares `a` fuera de 13 módulo 32, la premisa pide `Transfer a` en `Route` cuando `Direct27` no está acreditado, y `Converges (Y a)` fuera de `Route`. Aquí `X(a)=3*a+2`, `Y(a)=27*a+20` y `Transfer a = (Converges (X a) → Converges (Y a))`.

`Route` conserva las fases 12 y 23 módulo 27 de [LabelsOdd](../COLLATZ_ODD_RESIDUAL_20261213/lean/LabelsOdd.lean). Añade 35, 159, 69, 59, 19, 9, 37, 75 y 65 módulo 162. En cada fila el certificado enlaza `Y(b)` con `X(a)`, con `b` impar y menor que `a`.

El conteo **15 de 81 clases impares módulo 162**, antes del filtro módulo 32, es un diagnóstico aritmético. Las obligaciones de `ExpandedOdd` siguen abiertas. `zeroSource` es un lema separado. Para `a` impar con `a % 9 = 6`, da un `b` impar y menor con `X(a)=Y(b)`. Esa identidad se solapa con las rutas 69 y 159 módulo 162 y no cambia `Route`.

## Verificación reproducible

Desde la raíz del repositorio, con Python 3.10 o posterior:

```sh
python3 -IB outputs/COLLATZ_ODD_LABELS_TWO_20261213/verify.py
```

El verificador comprueba las [huellas del paquete](SHA256SUMS), las [fuentes fijadas](dependencies.json), el [recibo](receipts.json) y la [auditoría independiente](audit). También reproduce los nueve [libros físicos](data/routes.json) y el diagnóstico de clases. Lean 4.21.0 acredita las nueve filas, la equivalencia y el lema separado.

La opción `--lean` ofrece una reconstrucción independiente con Lean 4.21.0 en un directorio temporal.
