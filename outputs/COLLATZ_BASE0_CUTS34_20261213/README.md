# Dos familias adicionales del cilindro 45

Sean `C(n)` la llegada a 1, `X(i)=3i+2`, `Y(i)=27i+20` y
`P(i) = C(X(i)) → C(Y(i))`. En el [módulo Lean](lean/Base0Cuts34.lean)
se usa la [misma hipótesis inductiva](../COLLATZ_BASE0_CYLINDER45_20261213/lean/Base0Return45.lean#L11)
del retorno impar. En cada caso, para todo natural `j`, se obtiene
`P(a(t))` de `SmallIH (a(t))` con `a(t)=45+196608t`.
La premisa exige únicamente transferencias de índices impares menores que
`a(t)` con `Eligible0`, distintos de 15 módulo 32 y fuera de Direct27.

| Parámetro t | Auxiliar u | Pasos de L y X(u) | Pasos de S y Y(u) |
|---|---|---|---|
| 3 + 2¹⁰⁹ j | 2463 + 3⁸·2¹⁰⁶ j | 109 y 106 | 51 y 48 |
| 4 + 2⁶⁰ j | 435 + 3¹⁵·2⁴³ j | 60 y 43 | 53 y 36 |

Los resultados son [cut3Transfer](lean/Base0Cuts34.lean#L100) y
[cut4Transfer](lean/Base0Cuts34.lean#L160). Ambos aplican el lema
[finishFromI](lean/Base0Cuts34.lean#L35) con la misma cota inductiva.

## Sentido del transporte

En las dos filas se sigue el mapa abreviado. Un encuentro de las órbitas
de `L(t)=377+3^13 t` y `X(u)` permite deducir `C(X(u))` de `C(L(t))`.
El auxiliar es admisible y estrictamente menor. Si pertenece a Direct27
se aplica su lema directo. En el resto se usa la hipótesis inductiva.
Con `P(u)` se obtiene `C(Y(u))`. El otro encuentro, entre `Y(u)` y
`S(t)=5+3^9 t`, da `C(S(t))`. Que el segundo terminal valga 1 cuando
`j=0` no permite suponer que vale 1 para los demás parámetros.

| Familia | Primer terminal | Segundo terminal |
|---|---|---|
| 3 | 314 + 3⁷³ j | 1 + 2⁵⁸·3³¹ j |
| 4 | 380 + 3⁴² j | 1 + 2⁷·3³² j |

Se reutilizan los [tres caminos del origen](../COLLATZ_BASE0_CYLINDER45_20261213/lean/Base0Return45.lean#L225)
y `P(25+110592t)`, deducida de la misma hipótesis, para devolver la
transferencia del índice original. Estas dos progresiones no pueden
albergar un primer fallo de dicha inducción. El resto de los índices
impares y las cuatro familias base de los anclajes siguen pendientes.

## Verificación independiente

El archivo de [datos](data/cuts.json) contiene las palabras en el orden
L, X, S, Y y sus libros de pasos, impares y aditivo. Cada paso verifica
la paridad del intercepto y que la pendiente sea par. El control de los
dos coeficientes usa `2^k F^k(x) = 3^o x + B`.

Desde la raíz del repositorio con Python 3.10 o posterior, ejecute

```sh
python3 -IB outputs/COLLATZ_BASE0_CUTS34_20261213/verify.py
```

El control reutiliza el verificador fijado de la [entrega anterior](../COLLATZ_BASE0_CYLINDER45_20261213/verify.py).
Comprueba las [huellas](SHA256SUMS), las [dependencias](dependencies.json)
y la [reimportación](receipts.json). La opción `--lean` reconstruye los
módulos fijados y repite la auditoría con Lean 4.21.0. La publicación
incluye exclusivamente las dos construcciones positivas y su evidencia.
