# RELEVO COLLATZ · D2, cambio de terminal desde D

**Primer bloqueo exacto.** El nuevo terminal es $D=X(q)$ con
$q=3^5\cdot2^{3272}W$. Cumple $0<q<U$, rango uno y `Eligible0`.
Por tanto, el antecedente $C(X(U))$ y esta instancia de
`LowResidual0` dan $C(Y(q))$. El segundo brazo falla.
Un encuentro físico uniforme entre $Y$ y $Y(q)$ exigiría
al menos nueve impares desde $Y$, cuyos libros uniformes
admiten a lo sumo ocho.

## Primer brazo

Se conservan $m=3r$, $h=7+27r$, $a=3287$ y
$W=218651+839808r$. Los originales siguen siendo
$Y=(2^{3287}W-1)/3$ y $X(U)=(2^{3287}W-7)/27$,
donde $U=(2^{3287}W-61)/81$. La elección de terminal
se obtiene leyendo el extremo físico como etiqueta:

$$
D=3^6\cdot2^{3272}W+2=X(q),\qquad
81(U-q)=13085\cdot2^{3272}W-61>0.
$$

El libro desde $X(U)$ hasta $D$ sigue siendo $(15,9,70639)$,
en reloj ordinario 24. La identificación $D=X(q)$ aporta
cero pasos. Como $q$ es múltiplo de 8 y de 3, $q+2$ tiene
valoración diádica uno y $q+1$ evita los divisores 3 y 8192.
En la primera alternativa de `NeighborGuard`, $q=4b$ fuerza
$b$ par y $9b+1$ impar, incompatible con $2\cdot4^k c$.
La segunda exige $q\equiv1\pmod4$. Así se aplica exactamente
$C(X(q))\Rightarrow C(Y(q))$, con $Y(q)<Y$.
[Prefijo y original fijados](../ROW615_MIXTO/RESULTADO.md) · [Guarda vecina](../../../lean/Fusion701Pruned.lean)

## Segundo brazo

El objetivo es devolver $C(Y)$ desde $C(Y(q))$ por un encuentro
de dos libros, uno desde cada fuente. Para un libro
$(j,s,B_0)$, la pendiente tras el recorrido es
$3^s d/2^j$ si la de entrada es $d$. Las pendientes
iniciales son $2^{3294}3^7$ desde $Y$ y
$2^{3279}3^{16}$ desde $Y(q)$. Igualar las pendientes
fuerza $j_Y-j_q=15$ y $s_Y-s_q=9$.

La pendiente de salida desde $Y$ debe ser entera, de modo que
$j_Y\le3294$. Su libro fijado hasta $W$ es $(3287,1,1)$,
palabra $OE^{3286}$, reloj abreviado 3287 y ordinario 3288.
Todos los prefijos hasta 3287 contienen a lo sumo un impar.
En las siete posiciones adicionales puede haber a lo sumo
siete impares más. Así, $s_Y\le8$, frente a
$s_Y=9+s_q\ge9$. Esto también descarta intentar el
encuentro después del libro de entrada, ya en $W$.

## Residual vigente y evidencia

$q\equiv0\pmod8$ permanece en el residual de Base0. Las
guardas cubiertas de `CollatzResidualFirstRupture` exigen
un índice $w(t)=63484+73728t\equiv4\pmod8$. Para Base65,
$U\equiv3\pmod8$ conserva rango cero y `Eligible65`.
Las ocho exclusiones anteriores son $0$, $4$ o $7$ módulo 8.
Las dos nuevas fases K2 de `CollatzResidualEleven` son
$0\pmod8$ y la nueva familia Monks–Ansari usa la misma
semilla $7\pmod8$. Por tanto, $U$ pertenece al dominio
del complemento de las once exclusiones.
[Residual Base0](../../../lean/CollatzResidualFirstRupture.lean#L21) · [Residual Base65](../../../lean/CollatzResidualEleven.lean#L52)

La identidad del primer brazo y la contradicción del segundo
se verificaron en papel y por aritmética exacta de coeficientes.
La ronda llega a $C(Y(q))$ bajo `LowResidual0`. La conexión con
$C(Y)$ queda pendiente para esta etiqueta. Cero exclusiones
nuevas y `restOne` sigue pendiente globalmente.
Contraste reproducible · Salida · Recibo
