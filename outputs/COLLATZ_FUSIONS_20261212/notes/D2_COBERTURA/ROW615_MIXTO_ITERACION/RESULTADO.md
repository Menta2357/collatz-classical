# RELEVO COLLATZ · BLOQUEADO

## Lema uniforme e hipótesis

Desde el último $Y(p)$ de la fila 615, se pueden encadenar
exactamente 466 aplicaciones adicionales de `EEOEEEO` seguidas
por una transferencia menor. Conservamos
$m=3r$, $h=7+27r$, $a=3287$, $W=218651+839808r$ y el
original $U=(2^{3287}W-61)/81$, con $Y(U)=27U+20$.
Escribimos

$$
p_n=3^{9+4n}2^{3265-7n}W\qquad(0\le n\le466).
$$

Bajo $C(X(U))$ y la inducción local original de `LowResidual0`
para índices elegibles de rango bajo menores que $U$,
se obtiene $C(Y(p_n))$ para todo $0\le n\le466$.
El extremo fijado es $p_0=p$. Su convergencia bajo esas
premisas procede de los libros y transferencias anteriores.
[Primer brazo y punto de partida](../ROW615_MIXTO_INTERMEDIO/RESULTADO.md)

Para un índice $p_n=128t$, la comprobación física se
reduce a las identidades

$$
Y(128t)=3456t+20
\xrightarrow{EE}864t+5
\xrightarrow{O}1296t+8
\xrightarrow{EEE}162t+1
\xrightarrow{O}243t+2=X(81t).
$$

En cada eslabón, el libro es $(7,2,76)$ y el reloj
ordinario es 9. Por tanto, $C(Y(p_n))$ da
$C(X(p_{n+1}))$ por recorrido físico y después
$C(Y(p_{n+1}))$ mediante `LowResidual0`.
Se cumple $128p_{n+1}=81p_n$, de modo que
$0<p_{n+1}<p_n\le p_0<q<U$ y se conserva el precio
$Y(p_{n+1})<Y(U)$. Todos los $p_n$ son múltiplos de 24.
Así $p_n+2$ tiene rango uno y $p_n+1$ evita los divisores
3 y 8192. En la primera alternativa de `NeighborGuard`,
$p_n=4b$ da $b$ par y $9b+1$ impar, en contradicción
con $9b+1=2\cdot4^k c$. La segunda exige residuo 1 módulo 4.
Esto verifica `Eligible0` hasta el último índice.

El último índice es $p_{466}=3^{1873}2^3W$.
Las sumas de los recorridos nuevos son 3262 pasos
abreviados, 932 impares y 4194 pasos ordinarios. Son
sumas de libros separados entre transferencias, cada
uno con su aditivo 76. El libro original $Y(U)\to W$
sigue siendo $(3287,1,1)$, con reloj ordinario 3288.

## Primer falsador de la iteración

$W$ es impar, así que $p_{466}$ tiene valoración diádica
exacta 3 y $81p_{466}/128$ carece de índice entero.
La primera falsación física se observa en el paso 4.
Con $p_{466}=8T$ y $T$ impar, `EEO` lleva
$216T+20$ a $81T+8$, que es impar. El siguiente paso
de la palabra exigiría una división par. El prefijo
real tiene libro $(3,1,4)$ y reloj ordinario 4.

## Obstrucción del retorno a W

Pongamos $e_n=3265-7n$ y $a_n=9+4n$. Las pendientes
de $Y(p_n)$ y $W$ son $2^{e_n+7}3^{a_n+11}$ y
$2^7 3^8$. Igualar dos salidas físicas uniformes
fuerza por separado

$$
j_{Y(p_n)}-j_W=e_n,\qquad s_W-s_{Y(p_n)}=12+4n.
$$

En el cilindro fijado la pendiente limita $j_W$ a 7.
La palabra exacta `OOEOOOO` desde $W$ tiene libro
$(7,6,925)$, con reloj ordinario 13 y extremo
$1245293+3^{14}r$. Así $s_W\le6$. El retorno ya
falla en $n=0$, y la diferencia de impares exigida
crece hasta 1876 en $n=466$.

La diferencia de relojes también obliga a
$j_{Y(p_n)}\ge e_n$. Para $n\le465$, el prefijo
`EEOEEE` de longitud 6 llega a
$3^{a_n+4}2^{e_n-6}W+1$. Cada par `OE` desde
$2^k T+1$ con $k\ge2$ lleva a $3\cdot2^{k-2}T+1$.
Si queda $k=1$, se usa el impar final. Por tanto, a
la altura $e_n$ hay exactamente
$s=1+\lceil(e_n-6)/2\rceil$ impares, reloj ordinario
$e_n+s$ y aditivo $2^{e_n}c-20\cdot3^s$, con $c=1$
si $e_n-6$ es par y $c=2$ si es impar. Para $n=466$,
el prefijo de longitud $e_n=3$ contiene un impar.
En consecuencia, el encuentro exigiría al menos

$$
M_n=13+\left\lceil\frac{3259+n}{2}\right\rceil
\quad(n\le465),
\qquad M_{466}=1877
$$

impares desde $W$. Así, el mínimo crece de 1643 a 1877.

## Próxima obligación y evidencia

Para un refinamiento afín $r=r_0+dt$ con $d>0$,
la pendiente de $W$ permite a lo sumo
$7+\nu_2(d)$ pasos uniformes y los primeros siete
sólo tienen seis impares. Para retomar este tipo
de encuentro es necesario $\nu_2(d)\ge M_n-6$,
es decir, al menos 1637 para cualquier eslabón y
1871 para el último. Además deberían coincidir las
salidas con sus aditivos respectivos. La obligación
que queda es transportar $C(Y(p_n))$ a $C(W)$ con
un mecanismo que cumpla esas condiciones si usa
un encuentro físico uniforme.

La prueba en papel usa dos identidades de libro
uniformes, un contraste de paridad en el extremo
y aritmética exacta de coeficientes. Las premisas
`restOne` y `smaller` de la tabla D2 se conservan.
Cero exclusiones nuevas.
[Equivalencia vigente](../../../lean/CollatzResidualBase0Alternative2.lean) · Control local · Salida · Recibo
