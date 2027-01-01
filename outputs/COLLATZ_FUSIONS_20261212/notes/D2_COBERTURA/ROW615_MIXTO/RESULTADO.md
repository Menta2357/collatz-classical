# RELEVO COLLATZ · D2, representante mixto de la fila 615

## Resultado y primer bloqueo

En la clase fijada $m=3r$ del cilindro anterior, el menor
exponente del representante mixto es $a=3287$. El nuevo
original $Y=(2^{3287}W-1)/3$ entra físicamente en la fila
por $W$ y su índice $U=(2^{3287}W-61)/81$ pertenece al
complemento de las ocho exclusiones de Base65.

El contraste de un encuentro físico uniforme desde $X(U)$ hacia
$Z$, $B$ o $X(v)$ falla. Las pendientes admiten a lo sumo ocho
impares desde $X(U)$ en cualquier reloj de tal encuentro.
El prefijo de 15 pasos de ese mismo original ya contiene nueve.

## Selección, guardas y nuevo libro

Al fijar $m=3r$ se tiene $h=7+27r$,
$N=145767+559872r$ y $W=F(N)=218651+839808r$.
La pendiente de $W$ es $128\cdot6561$ y
$W\equiv2138\pmod{6561}$. El orden de 2 módulo 6561 es 4374.
En efecto, las potencias con exponentes 4374, 2187 y 1458
dan 1, 6560 y 2188, respectivamente. El residuo 2138 es
invertible módulo 6561. Como $2^{3287}\equiv4667\pmod{6561}$
y $4667\cdot2138\equiv5326\pmod{6561}$, la clase de
soluciones es $a\equiv3287\pmod{4374}$.

La congruencia fija $Y\equiv1775\pmod{2187}$ y por tanto
$Y=27U+20$ con $U\equiv65\pmod{81}$. El nuevo $Y$ es impar
y $3Y+1=2^{3287}W$. Su paso impar seguido de 3286 pasos pares
llega a $W$ con libro $(3287,1,1)$, en reloj abreviado 3287
y ordinario 3288. El libro desde $N$ hasta el mismo $W$ es
$(1,1,1)$, con reloj ordinario 2. Cada libro conserva su propia
fuente y su propio aditivo.

Se tiene $U\equiv3\pmod8$, de modo que $U+2$ es impar y
el rango es cero. Además, $U+1\equiv3540\pmod{4096}$.
Los índices de `Odd65Guard`, `Even65Guard` y `H0Guard` son
$7\pmod8$ por las fórmulas de sus semillas. Quedan verificadas
las tres condiciones de `Eligible65`.
[Eligible65](../../../lean/VecinosResiduals.lean) · [Semilla impar](../../../lean/Base65Odd.lean) · [Semilla de Nexo](../../../lean/Base65Nexo.lean) · [Semilla de H0](../../../lean/Base65H0.lean)

Las cinco familias K2Transfer16, D12, K2 larga, DoubleShadow46
fase 185 y fase 245 tienen índice $0\pmod8$. Las filas 151 y
379 tienen índice $4\pmod8$. El índice Monks–Ansari es una
instancia de `Base65H0.seed` y vale $7\pmod8$. Todas son
disjuntas del residuo 3 del nuevo $U$.
[Ocho exclusiones](../../../lean/CollatzResidualEight.lean#L92) · [Origen de Monks–Ansari](../../../lean/DescensoPosterior.lean#L8)

El único salto $P$ de la fila 615 tiene índice $v=3283+110592h$.
Conserva `Eligible0` y rango cero. La desigualdad
$v<4W<U$ permite consumirlo como transferencia en un índice
menor que el nuevo original. La orientación de la prueba es
$C(X(v))\Rightarrow C(Y(v))$, y el precio sigue siendo
$0<Z<N<Y$ para $Z=519+17496h$.
[Cadena 615 y libros padres](../../../lean/CoberturaD2SourceMeeting.lean)

## Contraste desde el antecedente

Se contrastó un solo tipo de puente después de la admisión.
Se buscó un par de libros físicos uniformes desde el antecedente
$X(U)=(2^{3287}W-7)/27$ y desde un ancla del lado fuente de
la fila. Las anclas son $Z$, el encuentro $B=1169+39366h$
y $X(v)=9851+331776h$. El libro padre de $Z$ a $B$ es
$(2,2,5)$ y el de $X(v)$ a $B$ es $(11,5,319)$.

El prefijo `OOEOOEOEOEOEOEO` avanza desde $X(U)$ hasta
$D=3^6\cdot2^{3272}W+2$. Su libro es $(15,9,70639)$ y
el reloj ordinario es 24. Las paridades son uniformes en
todo el cilindro.

Para un libro uniforme con pendiente de entrada $d$,
la pendiente de salida es $3^s d/2^j$. Debe ser entera
al restar los valores de salida para $r+1$ y $r$.
La pendiente de $X(U)$ es $2^{3294}3^5$. Igualar la
pendiente de su salida con la de cada ancla fuerza
las diferencias de relojes y de impares siguientes.

| Ancla $q$ | Pendiente | Máximo de $j_q$ | Máximo de $s_q$ | $j_X-j_q$ | $s_X-s_q$ |
|---|---:|---:|---:|---:|---:|
| $Z$ | $2^3 3^{10}$ | 3 | 3 | 3291 | 5 |
| $B$ | $2^1 3^{12}$ | 1 | 1 | 3293 | 7 |
| $X(v)$ | $2^{12}3^7$ | 12 | 6 | 3282 | 2 |

Para $X(v)$ el máximo de seis impares usa los cinco
impares ya certificados en sus primeros once pasos.
Los tres encuentros exigirían $j_X\ge3282$ y $s_X\le8$,
en contradicción con los nueve impares del prefijo de
15 pasos. El bloqueo vale para el encuentro uniforme en
esta clase, incluido el recorrido directo al extremo.

## Evidencia y obligación abierta

Se comprobaron en papel las congruencias y la contradicción
de pendientes, con reproducción exacta de las paridades y los
libros. Los libros de la cadena y el complemento de ocho
exclusiones proceden de padres Lean compilados.
Queda por obtener $C(Z)$ o $C(X(v))$ desde $C(X(U))$ por
otro mecanismo. Esta ronda no retira la nueva progresión.
`restOne` sigue pendiente globalmente.
Comprobación reproducible · Salida · Recibo
