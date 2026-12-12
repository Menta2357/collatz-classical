# K2 · Reserva 25 · Comprobación del encuentro 36/34

12 de diciembre de 2026 · La familia es $s=8+2^{23}z$, con $z$ natural. Se usa $F(x)=x/2$ si $x$ es par y $(3x+1)/2$ si es impar. Los dos relojes cuentan pasos de este mismo mapa.

## Resultado

Para todas las semillas de esta familia y todo $0\le n\le24$ se cumple

$$
F^{22+n}(A)\ne F^{20+n}(X(e)).
$$

Además, un encuentro anterior con la misma diferencia de dos pasos se conservaría hasta 46/44 por determinismo. El teorema `excluded_through_46_44` excluye así 45 pares, desde 2/0 hasta 46/44. En particular, falla 36/34. El extremo izquierdo se cuenta desde $A=F^{51}(X(a))$. Medido desde $X(a)$, el contraste solicitado es 87/34. La prueba cubre cada semilla individual aunque los sufijos cambien de paridad con $z$.

## La diferencia que impide el encuentro

En el prefijo izquierdo de 22 pasos hay 11 impares, con aditivo 18911504. En el derecho de 20 hay 9, con aditivo 986648. Estas cifras corrigen la primera lectura de los dos prefijos. Los extremos son

$$
L=701481248482113043244+4\cdot3^{55}z,\qquad
R=146662302950765+4\cdot3^{41}z,\qquad
L+4478041=3^{14}R.
$$

Para un tramo de $n$ pasos, con $i$ impares y aditivo $B$, el libro exacto es $2^n F^n(x)=3^i x+B$. Se demuestra por inducción $4B+2^n\le3^i2^n$. Por tanto, si $2^n\le4r$, entonces

$$
3^i x\le 2^n F^n(x)<3^i(x+r).
$$

Para $r=2^{22}=4194304$ se tiene $3^{13}(R+r)\le L$ y $L+r\le3^{14}R$. Si el brazo derecho acumula como máximo 13 impares más que el izquierdo, acaba estrictamente por debajo. Si acumula 14 o más, acaba estrictamente por encima. La prueba usa el coste aditivo y la separación entre potencias consecutivas de tres. De esta forma se evitan las enumeraciones por semilla y las hipótesis de que la palabra futura sea fija.

## Historia y transferencia condicional

Se conserva $a=\mathrm{originalIndex}(7437170461+2^{34}s)$, $q=19602470139+2^{24}3^{19}z$, $A=3^{25}q-1$, $e=(3^{12}q-3)/4$, $d=4\cdot3^{14}q-2$ y $c=3461478781910777610+7996018508417728512s$. Se verifican el rango y la admisión del original y de los índices menores $e<d<c<a$.

| Recorrido | Pasos | Impares | Aditivo |
|---|---:|---:|---:|
| $Y(a)\to Y(w)$ | 25 | 15 | 157852012 |
| $Y(w)\to Y(c)$ | 7 | 5 | 454 |
| $Y(a)\to Y(c)$ | 32 | 20 | 53591751044 |
| $X(a)\to A$ | 51 | 36 | 136321159403366056054 |
| $X(d)\to Y(e)$ | 4 | 0 | 0 |
| $Y(d)\to B^*$ | 2 | 1 | 2 |
| $X(c)\to B^*$ | 19 | 9 | 1379488 |

La hipótesis que falta es $C(A)\Rightarrow C(X(e))$. Con ella y con `LowResidual0` se usa $P(e)$, se recupera $C(X(d))$, se aplica $P(d)$, se enlaza en $B^*$ para obtener $C(X(c))$ y se aplica $P(c)$. Los 32 pasos históricos devuelven $C(Y(a))$. Son tres transferencias lógicas distintas de las aristas físicas. La prueba conserva los aditivos de ambas trayectorias incluso para sufijos variables.

No se retira ninguna clase de `Remaining65`. Quedan abiertos otros desfases, otros cortes y los relojes posteriores. 47/45 está fuera de la garantía del lema y su viabilidad permanece sin demostrar.

## Evidencia

[Costes y separación](../../../../lean/K2CostWindow.lean) · [Historia y teoremas de K2](../../../../lean/K2R25Clocks.lean) · [Control entero](../../../../checks/check_books.py) · Libros y control en z=0 · Auditoría por importación

Lean 4.21.0 compiló las dos hojas. La reimportación en otro proceso comprobó los axiomas de 25 teoremas públicos. Aparecen únicamente `propext`, `Quot.sound` y `Classical.choice`. Las 829 huellas del manifiesto heredado permanecen intactas. Ninguna recompilación de los padres. Recibo.

Los borradores previos conservan los errores de elaboración y el límite de tiempo en la composición de libros. Se resolvieron normalizando relojes y aditivos antes de componer. El recibo corresponde a las fuentes finales. Para reproducir las dos hojas y la auditoría con el entorno local se puede ejecutar `python3 verify.py K2CostWindow K2R25Clocks Audit` en esta carpeta.
