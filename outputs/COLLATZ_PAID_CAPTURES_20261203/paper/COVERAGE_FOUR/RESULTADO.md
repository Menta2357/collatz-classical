# Cobertura hasta J+7 retornos impares

Sea $q=721+486\ell$, con $\ell\ge0$, y definamos

\[
J=7q+2,\qquad K=J+3,\qquad H=2^{11q-1},\qquad N=\frac{4096H-4633}{729}.
\]

Sea $p=\nu_2(3^{J+2}-139)\in\{4,5,6,7\}$, $c=417-2^p$, $p'=\nu_2(3^K-c)$ y $W=(3^K-c)/2^{p'}$. Definimos $(L_*(4),L_*(5),L_*(6),L_*(7))=(11,10,9,12)$. Para cada una de las 16 parejas $p+1\le p'<L_*(p)$, **ningún impar positivo $m<N$ alcanza $W$ en $M\le J+7$ retornos acelerados**, con cualquier número de divisiones binarias. La unidad extiende la exclusión publicada en papel para $M\le K$ y usa directamente su decodificador de sufijos. [Prueba del presupuesto $K$](../COVERAGE_NEGATIVE/RESULTADO.md)

## Recorte de la caminata auxiliar

Sea $F(x)=x/2$ si $x$ es par y $F(x)=(3x+1)/2$ si es impar; sea $L$ el número de pasos de $F$ desde $m$ hasta $W$. Un retorno acelerado corresponde a una arista impar en esta caminata. El recorte se aplica cuando $K<M\le K+4$. El padre cubre $M\le K$ y también la imposibilidad de $L\le p'$ para cualquier $M$.

Con $L>p'$, conservamos los $p'$ pasos finales, de $r$ aristas impares y aditivo $B$. La identidad de ese sufijo da el estado inicial del sufijo $y=3^e-b$, con $e=K-r$ y $b=(c+B)/3^r$. El decodificador original cubre todas las paridades del sufijo; garantiza $0<b\le401$ y $r\le p'\le11$. En particular $e\ge J-8>0$. Antes de $y$ hay exactamente $M-r=e+d$ aristas impares, donde $d=M-K\in\{1,2,3,4\}$. Quitamos el prefijo que acaba inmediatamente después de su $d$-ésima arista impar. El nuevo inicio $X$ queda estrictamente antes de $y$, con $s>0$ pasos hasta $y$ y **exactamente $e$ aristas impares** en esos pasos. Esto preserva íntegro el sufijo ya decodificado.

Sobre una arista impar $F(x)+1=\tfrac32(x+1)$ y sobre una arista par $F(x)+1\le x+1$. Por tanto, dado que $m+1\le N$,

\[
X+1\le(3/2)^d(m+1)\le\frac{81}{16}N<\frac{256}{9}H. \tag{1}
\]

Si $A$ es el aditivo de $X$ a $y$, $2^s y=3^e X+A$ da

\[
X=U-a,\qquad U=2^s,\qquad a=(2^s b+A)/3^e\in\mathbb Z_{>0}.
\]

Se permiten $X$ y $a$ pares. Las primeras $s$ paridades de $X$ y $-a$ coinciden: son congruentes módulo $2^s$ al inicio, y cada paso afín sobre la misma paridad reduce el exponente de la congruencia en uno. El mismo libro aplicado a $-a$ lleva a $-b$. Con $G(x)=x/2$ para pares y $G(x)=(3x-1)/2$ para impares positivos, sigue $G^s(a)=b$. Multiplicar los pasos exactos produce

\[
\frac Ua=\frac{3^e}{b}P,\qquad P=\prod_{\substack{0\le i<s\\G^i(a)\ \mathrm{impar}}}\left(1-\frac{1}{3G^i(a)}\right). \tag{2}
\]

## Sombras sin período en su estado final

Si $b$ no es periódico, ningún estado se repite antes de $b$. Los $e$ estados impares distintos, ordenados como $x_i\ge2i-1$, dan $P\ge\prod_{i=1}^{e}i/(i+1)=1/(e+1)$. Así,

\[
\frac Ua\ge\frac{3^{J-8}}{401(J+4)}>29H>\frac{256}{9}H.
\]

La desigualdad con $29H$ es estricta en $q=721$ por comparación entera. El cociente crece al subir $q$ en una unidad por el factor $(2187/2048)(7q+6)/(7q+13)>1$ para $q\ge721$. Como $a\ge1$ y $U/a>1$, se obtiene $X+1=a(U/a-1)+1\ge U/a$, en contradicción con (1).

## Tres fases del ciclo de 17

Los únicos pares periódicos $(b,r)$ son $(17,3),(37,2),(41,2)$, sobre el mismo ciclo de 11 pasos con siete aristas impares. Sean $h_0$ el número de aristas impares hasta el **primer** acceso a $b$ y $n$ el número de vueltas completas después. El reloj exacto del recorte obliga a $h_0+7n=e$, de donde $h_0\equiv 5-r\pmod7$. El verificador aplica $G$ desde cada entero positivo hasta el mínimo indicado, incluidos los pares, y se detiene en el primer acceso a $b$ o en una repetición. Los accesos hallados dentro de esos intervalos son los siguientes.

| $(b,r)$ | $h_0\bmod7$ exigido | $(a,h_0)$ con acceso en el intervalo comprobado | $a_{\min}$ |
|---|---:|---|---:|
| $(17,3)$ | 2 | $(17,0),(21,3),(23,1),(25,6),(31,2)$ | 31 |
| $(37,2)$ | 3 | $(17,2),(21,5),(23,3)$ | 23 |
| $(41,2)$ | 3 | $(17,4),(21,7),(23,5),(25,3)$ | 25 |

Antes de ese primer acceso todos los estados impares son distintos. Son al menos 17, porque los impares positivos menores de 17 quedan en otros ciclos, como verifica el padre. Cada vuelta completa aporta a $P$ el factor $2^{11}/3^7$. Sustituyendo $e=h_0+7n$ en (2), para $\rho=2^{11/7}$ resulta la identidad

\[
\frac Ua=\frac{2^{11e/7}}b\prod_{x\;\mathrm{impar\ antes\ del\ primer\ acceso}}\frac{3x-1}{\rho x}.
\]

Para $x\ge37$ cada factor es al menos uno, ya que $(3\cdot37-1)^7>2^{11}37^7$ y $(3x-1)/x$ crece con $x$. Para $x=17,19,\ldots,35$, usamos $\rho<2973/1000$, verificado por séptimas potencias. Contar cada factor excepcional a lo sumo una vez da un producto inferior acotado estrictamente por

\[
\prod_{x=17,19,\ldots,35}\min\left(1,\frac{1000(3x-1)}{2973x}\right)>\frac{19}{20}.
\]

Además, $2^{11e/7}/H=2^{1+11(5-r)/7}>L_b$, donde $L_{17}=17$ y $L_{37}=L_{41}=52$. Las comparaciones enteras son $2^{29}>17^7$ y $2^{40}>52^7$. Por tanto $U/a>19L_bH/(20b)>1$ para $H\ge81$. Multiplicar por $a\ge a_{\min}$ da $X+1>\alpha H-(a_{\min}-1)$, con $\alpha=19L_b a_{\min}/(20b)$.

| $b$ | $\alpha$ | Margen de $\alpha H-(a_{\min}-1)$ sobre $(256/9)H$ en $H=81$ |
|---|---:|---:|
| 17 | $589/20$ | $1029/20$ |
| 37 | $5681/185$ | $29851/185$ |
| 41 | $1235/41$ | $4587/41$ |

Las tres pendientes del margen son positivas. Esto contradice (1) en cada fase periódica y completa la exclusión del presupuesto indicado. Las fuentes con $M>J+7$ y la activación del umbral en cada semilla permanecen abiertas en esta unidad.

## Reproducción

Ejecute `python3 -B verify_excess_four.py` desde esta unidad. El verificador fija por SHA-256 los tres artefactos de la unidad negativa publicada, reproduce su evidencia byte por byte y comprueba los primeros accesos y comparaciones exactas de la extensión. Se puede pasar `--parent-dir RUTA` si se extrajo la unidad negativa en otro directorio. La prueba es de papel con verificación aritmética exacta en Python. [Verificador](verify_excess_four.py) · [Evidencia](EVIDENCIA.json)

`NO_DENSITY_THEOREM` · `NO_RHO_CERTIFICATE` · `NO_ALMOST_ALL` · `NO_GLOBAL_COLLATZ_CLAIM`
