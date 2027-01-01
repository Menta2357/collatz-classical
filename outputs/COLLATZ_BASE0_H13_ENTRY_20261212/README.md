# Base0 · contraste del brazo de entrada para h ≥ 13

**Resultado en papel con verificación entera.** Un auxiliar concreto falla en los prefijos de paridad uniformes. Siguen abiertos otros auxiliares y la transferencia de entrada.

Se fija `t=6764+8192z`, `q=602+729z`, `z≥0`, `h=13+ν₂(q)`, `w=498759676+603979776z` y `c=236716023+286654464z`. Escribimos `X(u)=3u+2`, `Y(u)=27u+20`. El [retorno ya probado](../COLLATZ_BASE0_H13_RETURN_20261212/RESULTADO.md) da `Y(w)→K←Y(c)` con libros `(25,12,174682840)` y `(16,7,28949)`. Aquí sólo falta `C(X(w))⇒C(X(c))`.

## Fuente y primer encuentro

Se elige el primer corte útil de `X(w)`: tras `EO`,

`i=(2²⁴q−593)/27=374069757+452984832z`,

`4X(i)=3X(w)+2`.

El libro físico `X(w) --EO; (pasos, impares, aditivo)=(2,1,2)--> X(i)` transporta `C(X(w))` a `C(X(i))`. La fuente cumple `w−i=124689919+150994944z>0`; `i+2` es impar (`LowRank` de rango 0); `(i+1)%3=1`, `(i+1)%8192=6654`. Además `i=4a+1` y `(81a+25)%32=8`, lo que excluye `NeighborGuard`; `i%73728=47613≠63484`. Por ello `Outside` o la `LocalIH` original aportan `Transfer(i)` y se obtiene `C(Y(i))`. Esto conserva el precio `w`, sin usar convergencia global de menores.

## Segundo encuentro ensayado

En la variable `q` las entradas son `Y(i)=2²⁴q−573` y `X(c)=2¹⁷·9q−25`. Los términos de `q=0` se usan **sólo como identidades afines**, no como una órbita o una semilla física. La igualdad de pendientes tras prefijos físicos exige que el reloj de `Y(i)` exceda al de `X(c)` en 7 y su número de pasos impares lo exceda en 2.

Los prefijos tienen paridad fija para todo `z≥0` hasta los relojes 24 y 17, respectivamente. Entre los 18 pares de relojes posibles, sólo `(13,6)` y `(17,10)` cumplen también la diferencia de impares. Sus libros son:

| Origen | Palabra | Pasos | Impares | Aditivo | Terminal |
|---|---|---:|---:|---:|---|
| `Y(i)` | `OOEEEOOOOOEEE` | 13 | 7 | 7967 | `2¹¹·3⁷q−152` |
| `X(c)` | `OOOEOO` | 6 | 5 | 251 | `2¹¹·3⁷q−91` |
| `Y(i)` | `OOEEEOOOOOEEEEEEO` | 17 | 8 | 89437 | `2⁷·3⁸q−28` |
| `X(c)` | `OOOEOOOEEE` | 10 | 6 | 817 | `2⁷·3⁸q−17` |

El primer par difiere en 61 y el segundo en 11, para **todo** `z`. Son las primeras obstrucciones exactas del enlace elegido. El [comprobador de esta fuente](check.py) valida congruencias, palabras, paridades, aditivos y los 18 pares; no busca otras fuentes.

La cadena lógica se detiene después de `Transfer(i)`: no se ha transportado `C(Y(i))` a `C(X(c))`. Quedan sin excluir otra fuente, un encuentro posterior con ramas de paridad dependientes de `z`, o una inducción de rango estricta que proporcione ese enlace. La siguiente obligación es uno de esos enlaces, con ambos libros físicos y su guarda completa; sólo entonces se compone con el retorno 25/16.

## Verificación y alcance

En el mapa abreviado F, E divide un par entre dos y O lleva un impar x a (3x+1)/2. C expresa llegada a 1. Cada libro de n pasos y o impares desde x hasta y verifica la identidad 2ⁿy = 3ᵒx + B, con B el aditivo correspondiente.

La afirmación excluye una coincidencia **uniforme** con estos relojes en toda la progresión. La comparación de pendientes por sí sola no excluiría una coincidencia aislada. La prueba de precio y admisión sirve para invocar una hipótesis de transferencia en el auxiliar. No demuestra esa hipótesis de forma incondicional.

Con Python 3.10 o posterior, ejecutar desde esta carpeta con las aserciones habilitadas

    python3 -IB check.py

Las [definiciones de admisión](../COLLATZ_FUSIONS_20261212/lean/VecinosResiduals.lean) y [NeighborGuard](../COLLATZ_FUSIONS_20261212/lean/Fusion701Pruned.lean) fijan las condiciones utilizadas. La [equivalencia formal vigente](../COLLATZ_BASE0_PHASE103_20261212/sisters/CollatzResidualBase0OrdersComplete.lean) se conserva. No hay certificado Lean nuevo ni se retiran familias.
