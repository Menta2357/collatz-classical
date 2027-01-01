# Fase 13 y corolario P28 de 19 a 31

Paquete incremental sobre `a6bc3429cdfccc04972256f815ca0be0cc2bccee`. La integración parte del residual de 7/E199, identificado por el recibo `fb0ba446`. Incluye los módulos certificados de los que depende la fase 13 y que faltaban en esa base.

## Enunciado formalizado

`CollatzResidualBase0Rank0P53Phase13.convergence_iff_remaining` preserva la equivalencia entre la convergencia universal de Collatz y `Remaining0`. La única exclusión adicional es `i % 2048 = 13` en el dominio previo de transferencias admitidas. `fresh` muestra la retirada de `13 + 6144*t` y `pending21` mantiene la obligación de índice 21 en el exterior. Sigue abierta la premisa universal sobre el residual.

Para `a = 13 + 2048*t`, la cadena uniforme conserva `X(a) = 3*a+2` e `Y(a) = 27*a+20`. Las transferencias auxiliares van de `X` a `Y` y consumen sólo fuentes admitidas del exterior recortado. Los cinco encuentros usan los siguientes relojes abreviados.

| Brazos | Relojes | Terminal |
|---|---|---|
| `X(a), X(b)` | 4 / 9 | `71 + 10368*t` |
| `Y(b), X(c)` | 6 / 7 | `137963 + 20155392*t` |
| `Y(c), X(d)` | 17 / 12 | `3638 + 531441*t` |
| `Y(d), X(e)` | 12 / 9 | `404 + 59049*t` |
| `Y(e), Y(a)` | 8 / 10 | `89 + 13122*t` |

Los índices `b,c,d,e` son `1345+196608*t`, `24223+3538944*t`, `2269+331776*t` y `93+13824*t`. Las palabras de paridad, impares y aditivos constan en `evidence/phase13-books.json` y `lean/Books13.lean`.

## Corolario condicional y rango común

`p28_19_to_31` obtiene `Converges (3^19*d-1) → Converges (3^31*d-1)` para `d = 2^110*k-1` y `k > 0` bajo el mismo `Remaining0`. Sus cuatro márgenes se miden desde el índice original `j19 = (3^19*d-9)/12`. El corolario conserva el alcance de la exclusión de fase 13.

`Phase13.checked252` y `Phase13.checked` certifican `4096*R(j) < 729*R(i)` en 252 y 258 dependencias, respectivamente. El rango es `R(i) = peso(i)*(2*i+1)` y añade pesos 15553 y 3 en las fases 13 y 941. Las dos listas certifican descenso y ausencia de ciclos del grafo especificado. La cobertura de la fase 13 se obtiene por la cadena uniforme.

## Reproducción

```sh
python3 -IB outputs/COLLATZ_P53_PHASE13_P28_20261215/verify.py
```

El verificador comprueba las huellas, la clausura de imports, las actas de reimportación de Lean 4.21.0 y la aritmética de los recorridos y del rango. Los objetos que constan en los recibos se identifican por sus huellas. Las actas adjuntas documentan auditorías ya realizadas. El verificador se ejecuta con Python 3.10 o posterior.
