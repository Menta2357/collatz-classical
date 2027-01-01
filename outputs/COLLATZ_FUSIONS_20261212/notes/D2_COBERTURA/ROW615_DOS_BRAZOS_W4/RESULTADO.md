# RELEVO COLLATZ · D2 × Principia × Cogentic

## Dominio y resultado

Se conserva el cilindro $m=3r$, $h=7+27r$, $a=3287$ con
$r\ge0$, $W=218651+839808r$, $U=(2^{3287}W-61)/81$
y $Y(U)=27U+20$. Bajo $C(X(U))$ y la inducción local
original de `LowResidual0` en los índices elegibles de
rango bajo menores que $U$, se dispone de $C(Y(p_n))$
para $p_n=3^{9+4n}2^{3265-7n}W$, $0\le n\le466$.
[Cadena fijada](../ROW615_MIXTO_ITERACION/RESULTADO.md)

Se ensayó un solo corte auxiliar, $F^4(W)$ por `OOEO`.
El corte cumple simultáneamente etiqueta, precio y fase.
Su libro completa el brazo de regreso desde $C(Y(i))$.
El encuentro físico uniforme que debería alimentar $C(X(i))$
desde $C(Y(p_n))$ falla por pendientes para toda la cadena.

## Admisión en el mismo corte

El libro $16F^4(W)=27W+23$ da

$$
F^4(W)=368975+1417176r=27i+20,\qquad
i=13665+52488r.
$$

El valor tiene la etiqueta $20\pmod{27}$ y
$i\equiv57\pmod{81}$. El precio se verifica con
$0<i<W<p_{466}\le p_n<U$, así que $Y(i)<Y(p_n)<Y(U)$.

En ese mismo índice, $i\equiv1\pmod8$, de modo que
$i+2$ tiene rango cero y $i+1\equiv2\pmod8$.
También $i+1\equiv1\pmod3$. La primera alternativa
de `NeighborGuard` exigiría $i\equiv0\pmod4$.
En la segunda, $i=4b+1$ fuerza $b$ par y por tanto
$81b+25$ impar, en contradicción con el factor $32$
de la guarda. Esto verifica `Eligible0` en todo
el corte.

De Principia se reutiliza el chequeo conjunto de la
forma afín, el rango y el precio. De Cogentic se usa
la orientación de la transferencia menor entre
recorridos físicos con libros separados. El cálculo
de fase de esta fuente procede de $F^4(W)$.
[Principia, rango y precio](../../../lean/PrincipiaK2H.lean) · [Cogentic, transferencia local](../../../lean/K2DoubleShadow46R5Complement.lean#L217)

## Orientación y primera incompatibilidad

El primer brazo tendría que dar $C(X(i))$ desde
$C(Y(p_n))$. Con ese antecedente, la transferencia
menor $C(X(i))\Rightarrow C(Y(i))$ y el libro
$F^4(W)=Y(i)$ darían $C(W)$, que vuelve a
$C(Y(U))$ por el libro original.

| Fuente | Extremo | Palabra | Libro $(j,s,B)$ | Reloj ordinario |
|---|---|---|---|---:|
| $Y(U)$ | $W$ | $OE^{3286}$ | $(3287,1,1)$ | 3288 |
| $W$ | $Y(i)$ | `OOEO` | $(4,3,23)$ | 7 |
| $X(i)$ | $15374+59049r$ | `OEE` | $(3,1,1)$ | 4 |

El libro compuesto desde el mismo $Y(U)$ hasta $Y(i)$
es $(3291,4,27+23\cdot2^{3287})$, con reloj ordinario
3295. La transferencia aporta una implicación y cada
libro conserva su aditivo físico.

Las pendientes de $Y(p_n)$ y $X(i)$ son
$2^{3272-7n}3^{20+4n}$ y $2^3 3^9$. En un encuentro
físico uniforme la igualdad de las pendientes finales
exigiría

$$
j_{Y(p_n)}-j_{X(i)}=3269-7n,\qquad
s_{X(i)}-s_{Y(p_n)}=11+4n.
$$

La pendiente de $X(i)$ admite a lo sumo tres pasos
uniformes, y su palabra `OEE` contiene un solo impar.
Así $s_{X(i)}\le1$, incompatible con $s_{X(i)}\ge11+4n$.
Esta es la primera incompatibilidad de la nueva fuente.

## Evidencia, integración y próxima obligación

El resultado es una prueba en papel con reproducción
afín exacta de dos palabras fijas. Los recibos de
Principia y Cogentic documentan los lemas padres.
El complemento integrado de Base65 sigue siendo
`CollatzResidualP2H0.Remaining65`. Se conservan
`restOne` y `smaller`. Cero exclusiones nuevas.
[Equivalencia integrada](../../../lean/CollatzResidualBase0OrdersNoReserve.lean#L89) · [Control exacto](../../../checks/contraste.py) · Salida · Recibo

La próxima obligación para este corte es obtener
$C(X(i))$ desde $C(Y(p_n))$. Si se intenta por un
encuentro físico en $r=r_0+d t$, las diferencias de
reloj e impares anteriores se conservan. Por la cota
$M_n$ del tramo iterado, se requieren al menos $M_n-1$
impares desde $X(i)$, que admite a lo sumo $1+\nu_2(d)$.
Por tanto, se necesita $\nu_2(d)\ge M_n-2$, al menos
1641 para algún eslabón y 1875 desde el último.
También deben coincidir los extremos con sus aditivos
respectivos. Es una condición necesaria del mismo
selector.
