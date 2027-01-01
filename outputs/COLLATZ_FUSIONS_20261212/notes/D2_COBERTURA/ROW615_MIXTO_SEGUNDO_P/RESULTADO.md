# RELEVO COLLATZ · Segunda transferencia en el extremo W

**STOP exacto del selector.** Se fijó la entrada por divisiones
pares más corta entre los $Y(p)=2^bW$. Con $W\equiv5\pmod{27}$,
el menor $b\ge0$ que da
$2^bW\equiv20\pmod{27}$ es $b=2$. La etiqueta
$p=(4W-20)/27=32392+124416r$ es elegible y menor que el original.
El brazo que debería aportar $C(X(p))$ desde $C(Y(q))$ falla.
La igualdad de pendientes exigiría al menos diez impares desde
$X(p)$ y su reloj abreviado uniforme permite como máximo nueve.

## Etiqueta y orientación

Se conservan $m=3r$, $h=7+27r$, $a=3287$,
$W=218651+839808r$, $Y=Y(U)=(2^{3287}W-1)/3$ y
$U=(2^{3287}W-61)/81$. El primer brazo fijado lleva
$X(U)$ a $D=X(q)$ con libro $(15,9,70639)$ y reloj ordinario
24, donde $q=3^5\cdot2^{3272}W$. Con `LowResidual0`
se obtiene $C(Y(q))$ desde $C(D)$. Este contraste busca la
segunda transferencia en el extremo $W$ del original.
[Primer brazo fijado](../ROW615_MIXTO_TERMINAL/RESULTADO.md)

Para el candidato se tiene

$$
X(p)=97178+373248r,\qquad Y(p)=4W,\qquad 0<p<W<q<U.
$$

La desigualdad conserva el precio $Y(p)<Y(q)<Y$.
Como $p\equiv0\pmod8$, su rango es uno y $p+1$ evita el
divisor 8192. Además, $p+1\equiv2\pmod3$. La primera
alternativa de `NeighborGuard` requeriría $p=4b'$ con $b'$
par y $9b'+1$ par, lo que es imposible. La segunda requeriría
$p\equiv1\pmod4$. Así se verifica `Eligible0`.

El orden de consumo previsto era obtener $C(X(p))$ desde
$C(Y(q))$, aplicar $C(X(p))\Rightarrow C(Y(p))$ mediante
`LowResidual0` y transportar $C(Y(p))$ a $C(Y)$ por $W$.
Estos son los libros físicos del brazo de retorno, con sus
propias fuentes y aditivos.

| Fuente | Destino | Palabra | Libro $(j,s,B)$ | Reloj ordinario |
|---|---|---|---|---:|
| $Y(p)$ | $W$ | `EE` | $(2,0,0)$ | 2 |
| $Y$ | $W$ | $OE^{3286}$ | $(3287,1,1)$ | 3288 |

## Primer bloqueo del antecedente

Se contrastó un encuentro físico uniforme de $Y(q)$ y $X(p)$
en el cilindro fijado. Las pendientes de entrada son
$2^{3279}3^{16}$ y $2^9 3^6$, respectivamente. Para cada
libro, la pendiente de salida es $3^s d/2^j$.
La igualdad de ambas salidas fuerza

$$
j_{Y(q)}-j_{X(p)}=3270,\qquad s_{X(p)}-s_{Y(q)}=10.
$$

La pendiente desde $X(p)$ debe ser entera y por tanto
$j_{X(p)}\le9$. Así se tendría a la vez
$10\le s_{X(p)}\le j_{X(p)}\le9$. El caso de un solo
libro directo $Y(q)\to X(p)$ falla incluso tras una
restricción afín adicional $r=r_0+d t$ con $d>0$.
El factor común $d$ se cancela y la valoración ternaria
exigiría $16+s=6$. El STOP concierne al selector fijado
y a estos libros.

## Residual vigente y evidencia

$U\equiv3\pmod8$ sigue disjunto de las once exclusiones
ya cotejadas. El R5 completo y R26 tienen índice
$0\pmod8$. Monks89 es una instancia de la semilla H0,
de residuo 7. P2–H0 tiene índice
$1224259939539830783+1459166279268040704s\equiv7\pmod8$.
Así queda comprobada también la disjunción de $U$ con P2–H0.
El nuevo residual Base0 de reserva 14 conserva el complemento
Base65 de P2–H0.
[Complemento P2–H0](../../../lean/CollatzResidualP2H0.lean#L104) · [Índice P2–H0](../../../lean/P2H0Transfer.lean) · [Equivalencia vigente](../../../lean/CollatzResidualBase0Reserve14.lean#L50)

El contraste es una prueba en papel con control afín exacto.
El antecedente $C(X(p))$ sigue abierto para esta ruta.
Cero exclusiones nuevas y `restOne` sigue pendiente globalmente.
Comprobación reproducible · Salida · Recibo
