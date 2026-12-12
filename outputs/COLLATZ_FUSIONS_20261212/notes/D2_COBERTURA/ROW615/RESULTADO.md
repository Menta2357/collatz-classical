# RELEVO COLLATZ · D2, fila 615

## Primer bloqueo exacto

En el cilindro $h=7+9m$, la fila 615 admite una entrada física desde
el original de Base65 $Y(U)=27U+20$, con
$U=2226012193748612+2849934139195392m$. Su único salto $P$ cumple
`LowRank`, `Eligible0` y $v<U$. El primer bloqueo está en el
antecedente $X(U)$. Un encuentro con el extremo o con cualquiera
de los dos puntos fijados del lado fuente exigiría a lo sumo siete
impares desde $X(U)$. En todos los relojes de encuentro admisibles,
el prefijo físico ya acumula ocho. El bloqueo vale para pares de
libros físicos uniformes en el cilindro seleccionado.

## Forma fijada y admisión

Se usó la palabra `OOOeeeeeeoPOOEOOEOEEEEoo` de
`CoberturaD2SourceMeeting.Row615`. Escribimos $F$ para el paso
abreviado, $N=615+20736h$ y $W=F(N)=923+31104h$. El cambio
de foco fue buscar el encuentro en $W$, donde pueden confluir
los dos originales de los libros de entrada. La forma que se
contrastó fue $Y(U)=2^{38}W$. En efecto,
$2^{38}\cdot923\equiv74\pmod{243}$ y la pendiente de $W$ es
múltiplo de 243. Esto hace posible $U\equiv65\pmod{81}$.
Al dividir la identidad $Y(U)=27U+20$ se obtiene
$U=9396752152196+316659348799488h\equiv47+72h\pmod{81}$.
La condición de Base65 fija $h\equiv7\pmod9$.
[Cadena de la fila 615](../../../lean/CoberturaD2SourceMeeting.lean)

La identidad $U=308+324(6870408005396+8796093022208m)$
da rango uno y `Eligible65` por `rankOne65Eligible`.
Como $U\equiv4\pmod8$, queda fuera de las cuatro progresiones
K2, D12, larga y DoubleShadow46, que son $0\pmod8$.
El residuo de $U$ módulo 165888 es 89732. Los residuos de
las filas 151 y 379 son 30764 y 100100, respectivamente.
[Complemento anterior](../../../lean/Base65FiveResidual.lean#L21) · [Índice de la fila 379](../../../lean/D2Row379LowResidual.lean#L50)

El índice de la transferencia es
$v=3(1094+36864h)+1=3283+110592h$. El salto escrito va de
$Y(v)=88661+2985984h$ a $X(v)=9851+331776h$, y la prueba
consume $C(X(v))\Rightarrow C(Y(v))$. El índice cumple
$v\equiv3\pmod4$, de modo que $v+2$ es impar y
`NeighborGuard` queda descartada. Además,
$v+1\equiv2\pmod3$ y $v+1\equiv4\pmod8$. Estas fases
descartan las divisibilidades por 3 y 8192. El rango de $v$ es
cero. La diferencia $U-v=2226012192971185+2849934138200064m$
es positiva, así que basta la transferencia en el dominio
restringido a índices menores de `LowResidual0`.
Si $Z=519+17496h$, se conserva el precio $0<Z<N<Y(U)$.

## Libros y contradicción

Cada libro $(j,s,B_0)$ satisface
$2^j\,\mathrm{destino}=3^s\,\mathrm{fuente}+B_0$.
El reloj abreviado es $j$ y el ordinario es $j+s$.
El salto $P$ aporta cero a los relojes físicos y al aditivo.
Los encuentros de la fila son $A=2078+69984h$ y
$B=1169+39366h$.

| Fuente | Destino | Palabra física | $(j,s,B_0)$ | Ordinario |
|---|---|---|---|---:|
| $Y(U)$ | $W$ | $E^{38}$ | $(38,0,0)$ | 38 |
| $N$ | $W$ | `O` | $(1,1,1)$ | 2 |
| $N$ | $A$ | `OOO` | $(3,3,19)$ | 6 |
| $Y(v)$ | $A$ | `OEEEEEE` | $(7,1,1)$ | 8 |
| $X(v)$ | $B$ | `OOEOOEOEEEE` | $(11,5,319)$ | 16 |
| $Z$ | $B$ | `OO` | $(2,2,5)$ | 4 |
| $X(U)$ | $D$ | `EOOOEOEOEOEOEO` | $(14,8,34226)$ | 22 |

El cálculo afín da $D=2674230835544066+3423782572130304m$.
Los catorce pasos son físicos en todo el cilindro. En particular,
un recorrido con $j_X\ge14$ desde $X(U)$ tiene $s_X\ge8$.
Reproducción exacta de los libros

Si un libro uniforme parte de pendiente $d$, su pendiente de salida
es $3^s d/2^j$ y es entera. Se obtiene restando las ecuaciones
del libro entre $m+1$ y $m$. Igualar dos salidas fuerza por
separado sus exponentes de 2 y de 3. La pendiente de $X(U)$ es
$2^{45}3^5$. Para un ancla $a$ del lado fuente se obtienen las
siguientes obligaciones.

| Ancla $a$ | Pendiente | Máximo de $j_a$ | Máximo de $s_a$ | $j_X-j_a$ | $s_X-s_a$ |
|---|---:|---:|---:|---:|---:|
| $Z$ | $2^3 3^9$ | 3 | 3 | 42 | 4 |
| $B$ | $2^1 3^{11}$ | 1 | 1 | 44 | 6 |
| $X(v)$ | $2^{12}3^6$ | 12 | 6 | 33 | 1 |

En $X(v)$ los primeros once pasos contienen cinco impares.
Por ello, en como máximo doce pasos puede haber a lo sumo seis.
En las tres filas el eventual encuentro exigiría $j_X\ge33$ y
$s_X\le7$. Esto contradice el libro de catorce pasos.
En particular, queda descartado también un recorrido directo
de $X(U)$ al extremo, que correspondería a $j_a=s_a=0$.

## Evidencia Lean y obligación abierta

Los cuatro libros de la palabra D2 y el precio $0<Z<N$ están
certificados en el padre compilado `CoberturaD2SourceMeeting`.
Se reutilizó `rankOne65Eligible` para la admisión de $U$.
El empalme, la admisión del salto y la contradicción de pendientes
se comprobaron en papel con reproducción por enteros exactos.
El recibo fija las fuentes y objetos compilados usados.
[Lean de los libros padres](../../../lean/CoberturaD2SourceMeeting.lean) · Recibo

Para descargar esta progresión hace falta obtener $C(Z)$ o
$C(X(v))$ desde $C(X(U))$ por una construcción fuera del encuentro
físico uniforme rechazado, con sus hipótesis explícitas. La
implicación `Transfer U` queda abierta para esta forma.
`restOne` sigue pendiente globalmente.
