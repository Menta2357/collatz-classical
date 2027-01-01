# Rango 0 · retorno impar con desplazamiento en el cilindro 45

Con el mapa abreviado de Collatz se escribe `C(n)` para la llegada a 1.
Las letras E y O representan, respectivamente, `x/2` en los pares y
`(3x+1)/2` en los impares. Cada libro `(k,o,B)` conserva la palabra de
longitud `k` con `o` pasos impares y la igualdad `2^k F^k(x) = 3^o x + B`.

Sean `L(t) = 377 + 3^13 t`, `S(t) = 5 + 3^9 t` e
`I(t) = C(L(t)) → C(S(t))`. La [equivalencia de rango 0](../COLLATZ_BASE0_RANKS_20261213/lean/CollatzResidualBase0Rank0.lean#L131)
sigue vigente. Esta entrega es local y conserva las hipótesis de transferencia.

**Resultado principal en Lean** · [Base0Return45.shiftedOriginal](lean/Base0Return45.lean#L274)
deduce `Transfer (originalA t)` de `SmallIH (originalA t)` para cada
`t = 7113 + 2^48 j`. La hipótesis se limita a transferencias de índices
estrictamente menores, impares, con `Eligible0`, distintos de 15 módulo 32
y exteriores a `Base0Direct27.Direct`. Si una fuente cumple la condición
directa, se aplica el teorema correspondiente sin recurrir a la hipótesis.
La familia queda excluida como lugar de un primer fallo bajo esa inducción.
No se presupone que todo natural menor converja.

## Dos encuentros con el mismo parámetro de destino

Para cualquier natural `j`, tomamos

```text
t  = 7113 + 2^48 j
t' = (9t − 17)/256 = 250 + 9·2^40 j = 250 + 2048·(9·2^29 j) < t.
```

| Brazo | Libro desde t | Libro desde t' | Terminal compartido en ese brazo |
|---|---|---|---|
| L | (48,17,292107527174036) | (40,15,2654987668115) | 5204 + 205891132094649 j |
| S | (44,16,24947905077440) | (36,14,103681375589) | 344 + 13556617751088 j |

El primer encuentro permite pasar de `C(L(t))` a `C(L(t'))`.
Aplicamos `I(t')` para llegar a `C(S(t'))`. El segundo encuentro devuelve
`C(S(t))`. Los dos terminales son distintos. Los [datos del retorno](data/odd.json)
contienen las cuatro palabras y ambos coeficientes afines.

## Cómo se justifica I(t')

Para `t' = 250 + 2048 p` y `a(s) = 45 + 196608 s`, la [fila 250](data/row250.json)
encadena cuatro encuentros y tres transferencias orientadas
`P(i) = C(3i+2) → C(27i+20)`. Sus índices son

```text
i₁ =  6227829 +  51018336 p
i₂ = 36864031 + 301989888 p
i₃ = 49152039 + 402653184 p
a(t') = 49152045 + 402653184 p.
```

Los tres índices son menores que `a(t')`, incluso el tercero, cuyo margen
es exactamente 6. Para el retorno impar se usa `p = 9·2^29 j`. Por ello las
dependencias se miden respecto de `a(t)` y se conserva la premisa inductiva.

## Relación con la transferencia original

Para `a = 45 + 196608 t` y `b = 25 + 110592 t`, los caminos físicos son

| Trayecto | Palabra | Libro |
|---|---|---|
| X(a) a L(t) | OEOOOEOOOOEOEEOO | (16,11,437933) |
| X(b) a S(t) | OEEOEEOOEOEE | (12,5,1769) |
| Y(a) a Y(b) | OOEE | (4,2,5) |

Desde `C(X(a))` obtenemos `C(L(t))`. El lema `shiftedOdd` da `I(t)` y con ello
`C(S(t))`, de donde se recupera `C(X(b))`. La prueba aplica `P(b)` para
obtener `C(Y(b))` y volver a `C(Y(a))`. Esta dependencia se justifica
con la misma hipótesis de transferencias para índices impares admisibles
menores, ya que `a-b = 20 + 86016 t > 0`.

## Anclajes y complemento

En [Base0Anchor45](lean/Base0Anchor45.lean) se prueban para
`(τ,h) = (0,41), (121,52)` las equivalencias
`I(τ+2^h·4z) ↔ I(τ+2^h·3z)`. El paso EO usa el libro `(2,1,2)`
en cada brazo. El índice disminuye si `z>0`. La inducción requiere aún
`I(τ+2^h·q)` e `I(τ+2^(h+1)·q)` para todo `q` impar en cada anclaje.
El retorno con desplazamiento está fuera de esos dos dominios.

Los [ocho retornos tempranos](data/early.json) son disjuntos entre sí y de las
dos progresiones de anclaje. Cada uno prueba una reducción estricta a un
destino de las clases 299 módulo 512, 43 módulo 1024 o 920, 990, 1803
módulo 2048. Se requiere explícitamente `I(t')` para cada destino. La única
fila de destino desarrollada aquí es 250 módulo 2048 para el retorno impar.

Esta prueba deja abiertos los cuatro casos base y el resto de las
transferencias impares. No implica una cota sobre la densidad de originales
convergentes ni la conjetura de Collatz.

## Reproducción

Desde la raíz del repositorio con Python 3.10 o posterior, ejecute

```sh
python3 -IB outputs/COLLATZ_BASE0_CYLINDER45_20261213/verify.py
```

El control comprueba [huellas](SHA256SUMS), [dependencias](dependencies.json),
[recibos](receipts.json) y registros de [reimportación](audit).
Calcula paridades, relojes, impares, aditivos y ambos coeficientes afines de
las palabras. Las pendientes pares en cada paso validan la misma rama para
todos los parámetros. La auditoría [complementaria](audit/CheckRemaining.lean) consulta los axiomas de los teoremas públicos que faltaban en los dos recibos. El control aritmético es independiente del núcleo de
Lean. La opción `--lean` reconstruye la cadena fijada en un directorio
temporal y repite las auditorías con Lean 4.21.0.
