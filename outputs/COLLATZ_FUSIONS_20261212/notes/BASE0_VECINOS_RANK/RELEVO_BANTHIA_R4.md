# RELEVO COLLATZ · Base0 × Vecinos × bloques inversos

**Estado:** STOP acotado en papel; diagnóstico físico exacto, sin hoja Lean nueva.
Banthia inspira el cambio de representación por preimágenes y traslaciones;
ningún resultado suyo se usa como regla de activación.

## Objetivo, historia y recibo

Se fija `h=10`, `σ=3`, `α=ν₂(v+1)=15` y el mismo origen
`N(r)=w(t(r))`, donde

`t(r)=104451692+2^28r`, `e(r)=11166689+28697814r`,
`U(r)=2·3^12e(r)`.

Los extremos de los libros de sombras de Nexo son `A=U−19` y
`B=U−5`; sus libros se toman como premisas de papel, sin repetirlos.
El padre vigente es
[`CollatzResidualBase0OrdersNoReserve.lean`](../../lean/CollatzResidualBase0OrdersNoReserve.lean),
con recibo.
Las transferencias adicionales deben salir de `Outside`, derivado del
residual fuera del soporte histórico, o de una inducción de rango estricta.

El diseño de dos transferencias conserva el sentido

`C(A) ⇔ C(X(I)) →[P(I)] C(Y(I)) ⇔ C(X(J)) →[P(J)] C(Y(J)) ⇔ C(B)`.

Si se cerrara este enlace, los libros de sombras y los cortes originales
volverían a `Y(w(t))`. Aquí el enlace central queda abierto.

## Primer brazo y cambio de corte del segundo

La primera fuente es `I=2U/9−5=4·3^10e−5`. Su libro es
`X(I) --O; reloj 1, impares 1, aditivo 1--> A`.

Se cambia el corte del segundo brazo: para el residuo que se describe
abajo, `B --OEEOEEOOOEO; reloj 11, impares 6, aditivo 5563--> Y(J)`,
con

`J=(27U−1446)/2048`, `X(J)=(81U−242)/2048`.

La integridad de `J` equivale a `U≡1874 (mod 2048)`, es decir,
`r≡4 (mod 512)` en esta historia. En esa misma clase el libro de 11
pasos conserva su palabra. Fuera de `r≡4 (mod 512)`, **este** segundo
auxiliar no es entero.

Para verificar un único cilindro físico que contenga el control
solicitado se fija

`C := {r=4+2^25j : j∈Nat}`.

En `r=4`, `t=1178193516`, `e=125957945`,
`U=133878432497490`, `N=86865851611132`,
`I=29750762777215`, `J=1764998865933`.
Los dos son positivos y están bajo el mismo `N`, con márgenes
`N−I=57115088833917` y `N−J=85100852745199`.

Para todo `r∈C`, los incrementos son

`ΔN=9·2^66j`, `ΔI=2^28·3^25j`, `ΔJ=2^16·3^30j`.

Como `ΔN>ΔI,ΔJ`, los márgenes siguen positivos. Los incrementos
conservan también las etiquetas de admisión:

| Fuente | LowRank | `(i+1)%3` | `(i+1)%8192` | Exclusión de `NeighborGuard` | `i%73728` |
| --- | ---: | ---: | ---: | --- | ---: |
| `I` | 0 | 2 | 2688 | `I%4=3` | 35455 |
| `J` | 0 | 1 | 1038 | `J=4a+1` pero `(81a+25)%32=12` | 17421 |

Por tanto `Outside` admitiría `P(I)` y `P(J)` para todo `C`; no se
emplea `LowResidual0` global ni se cambia el origen. Los incrementos
de `Y(I)`, `X(J)` y `B` son divisibles por `2^28`, `2^16` y `2^11`,
respectivamente, así que las palabras comprobadas a esos relojes se
levantan a todo `C` con los mismos impares y aditivos.

## Filtro de pendientes e interceptos antes de prolongar

El enlace central sería entre `Y(I)=6U−115` y
`X(J)=(81U−242)/2048`. Si sus libros tienen relojes `p,q`,
impares `o_L,o_R` y aditivos `A_L,A_R`, la igualdad afín exige

`p=q+12`, `o_R=o_L−3`,
`A_L−4096A_R=2621·3^o_R`.

Se contrastaron solamente los 17 pares `q=0,…,16`, `p=q+12` en el
primer punto `r=4`. Las diferencias `o_L−o_R` fueron, en ese orden,

`[8,8,9,8,7,7,7,7,8,7,7,8,9,8,8,9,10]`.

Ninguna vale 3. El primer falsador es `q=0,p=12`, donde las cuentas
son `o_L=8`, `o_R=0`. Como las palabras hasta `p=28`, `q=16` se
conservan en `C`, el fallo de pendiente vale para **todo** `C` dentro
de esta ventana. No se computaron libros centrales más largos; el
intercepto queda como filtro para el siguiente candidato, no como
premisa satisfecha.

## Traslación con igual multiplicador

Como segunda representación se tomó `J'=I+c`, `c∈ℤ`, manteniendo el
multiplicador de `U`. En reloj 11, el libro izquierdo tiene 8 impares
y aditivo `14311`; para igualar pendientes, el derecho necesita 10
impares, es decir, una sola posición par. Para las once posiciones
posibles su aditivo `A_R` satisface `58025≤A_R≤116050`. La igualdad
de interceptos fuerza

`c=(27433−A_R)/3^11`.

El numerador está estrictamente entre `−3^11` y `0`; no existe
traslación entera. Esta alternativa se detiene antes de comprobar
fase, precio o una segunda captura.

## Complemento y próxima obligación

La activación del auxiliar de 11 pasos es exactamente
`r≡4 (mod 512)`. El cilindro comprobado es `r≡4 (mod 2^25)`.
El complemento se separa en: `r≠4 (mod 512)`, donde este `J` no
existe; y `r≡4 (mod 512)` pero `r≠4 (mod 2^25)`, donde este `J`
existe pero el contraste de palabras no se ha trasladado. En el
cilindro comprobado, sólo se excluyen los enlaces centrales con
`0≤q≤16`; no se afirma un STOP para todos los relojes.

La obligación siguiente es un segundo auxiliar o un corte con
`LowRank`, `Eligible0`, soporte exterior, pendiente e intercepto
compatibles **antes** de computar palabras largas, seguido de ambos
libros físicos y del retorno por los cortes de `N(r)`. No se toca
Base65 ni se atribuye a Banthia una activación.
