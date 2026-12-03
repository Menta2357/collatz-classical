# Cobertura · Sector negativo del umbral adaptativo

**Exclusión completa dentro del presupuesto de retornos impares.** Sea $q=721+486\ell$ con $\ell\ge0$, y definamos

\[
J=7q+2,\qquad K=J+3,\qquad H=2^{11q-1},\qquad
N=\frac{4096H-4633}{729}.
\]

Sea $p=\nu_2(3^{J+2}-139)\in\{4,5,6,7\}$, $c=417-2^p$, y $p'=\nu_2(3^K-c)$. El sucesor impar de $(3^{J+2}-139)/2^p$ es $W=(3^K-c)/2^{p'}$, y $p'\ge p+1$. Si

\[
p'<L_*(p),\qquad (L_*(4),L_*(5),L_*(6),L_*(7))=(11,10,9,12),
\]

ningún impar positivo $m<N$ alcanza $W$ en $M\le K=J+3$ retornos acelerados. La exclusión admite cualquier reloj binario auxiliar. El motor es una clasificación finita de sufijos y dos estimaciones uniformes de precio, independientes del ZIP del chat.

## Decodificador completo

Escribimos $F(x)=x/2$ si $x$ es par y $F(x)=(3x+1)/2$ si es impar. Una palabra de $L$ pasos abreviados tiene libro $2^L F^L(x)=3^R x+B$, donde $R$ cuenta las aristas impares. Una llegada acelerada en $M$ retornos aporta exactamente $M$ aristas impares en este reloj.

Para todo $x>0$, $F(x)+1\le(3/2)(x+1)$. Si $L\le p'\le11$ y $m<N$, el supuesto encuentro daría $2^{p'}(W+1)\le3^{p'}N$. Sin embargo, $3^K-401>6\cdot3^{11}H$ y $N<6H$. La primera desigualdad se comprueba por enteros en $q=721$. Para $q$ creciente, $3^K/H$ aumenta por el factor $2187/2048$, y $401/H$ disminuye.

Si $L>p'$, cortamos exactamente $p'$ pasos antes de $W$. Para cada palabra de paridad posible de ese tamaño, sean $r$ sus aristas impares y $B$ su aditivo. En el paso de índice $i$ contado desde cero, la arista impar actualiza $(r,B)$ a $(r+1,3B+2^i)$ y la par conserva ambos. Igualar los libros obliga a que el estado de corte sea

\[
y=3^e-b,\qquad e=K-r,\qquad b=\frac{c+B}{3^r}\in\mathbb Z_{>0}.
\]

El verificador enumera las $2^{p'}$ palabras para cada una de las 16 parejas $p+1\le p'<L_*(p)$. La divisibilidad es un filtro necesario. Conservar candidatos adicionales solo amplía la obligación de precio. La tabla de candidatos y cada ruta de sombra hasta la primera repetición se guardan en la evidencia.

| $p$ | $p'$ examinados | Palabras retenidas, en orden | Sombras periódicas $(b,r)$ |
|---|---|---|---|
| 4 | 5 a 10 | 9, 9, 14, 14, 15, 15 | $(17,3)$ |
| 5 | 6 a 9 | 11, 11, 12, 12 | $(17,3)$ |
| 6 | 7 a 8 | 12, 12 | $(17,3)$ |
| 7 | 8 a 11 | 17, 17, 18, 18 | $(17,3),(37,2),(41,2)$ |

Hay 37 sombras distintas y todas satisfacen $b\le401$.

## Precio de las sombras no periódicas

Sea $s=L-p'>0$ y sea $h=M-r$ el número de aristas impares hasta el estado de corte. El presupuesto da $0\le h\le e$. Si $A$ es el aditivo de ese prefijo, su libro obliga a

\[
m=U-a,\qquad U=2^s3^{e-h},\qquad a=\frac{2^s b+A}{3^h}>0 .
\]

$a$ es un entero impar. Como $m\equiv-a\pmod{2^s}$, las primeras $s$ paridades de $m$ y $-a$ son iguales. Por la identidad afín, $F^s(-a)=-b$. Equivale a $G^s(a)=b$, con $G(x)=x/2$ en pares y $G(x)=(3x-1)/2$ en impares positivos. Multiplicar los pasos exactos da

\[
\frac{U}{a}=\frac{3^e}{b}P,\qquad
P=\prod_{\substack{0\le i<s\\G^i(a)\;\mathrm{impar}}}
\left(1-\frac{1}{3G^i(a)}\right).
\]

Si $b$ no es periódico, la trayectoria hasta $b$ carece de repeticiones. Ordenando sus $h$ impares distintos como $x_i\ge2i-1$, cada factor satisface $1-1/(3x_i)\ge i/(i+1)$. Así

\[
\frac Ua\ge\frac{3^e}{b(h+1)}
\ge\frac{3^{J-8}}{401(J+4)}>6H.
\]

La última desigualdad se verifica por enteros en $q=721$. El cociente entre ambos lados aumenta al subir $q$ en una unidad, por el factor $(2187/2048)(7q+6)/(7q+13)>1$. Resulta $m+1>6H>N+1$ para la familia entera.

## Precio en las tres fases periódicas

Las tres fases pertenecen al ciclo de 17, de 11 pasos y siete impares. Cada vuelta completa aporta al producto $P$ el factor $g=2^{11}/3^7<1$. Si el primer acceso a $b$ usa $h_0$ impares y luego hay $n$ vueltas, $h=h_0+7n\le e$. Por tanto,

\[
\frac Ua=\frac{3^eP_0g^n}{b}
\ge\frac{2^{11e/7}}b
\prod_{x\;\mathrm{impar}\;\mathrm{antes\ del\ primer\ acceso}}
\frac{3x-1}{2^{11/7}x}.
\]

Los impares del primer acceso son distintos. Además, son al menos 17, pues la órbita $G$ de cada impar positivo menor que 17 termina en otro ciclo. Para $x\ge37$ el último factor es al menos uno, como fija la comprobación entera $(3\cdot37-1)^7>2^{11}37^7$. Los únicos factores menores posibles corresponden a los diez impares entre 17 y 35 y cada uno es al menos $50/51$. Luego el producto es al menos $(50/51)^{10}\ge41/51$.

Si $(b,r)=(17,3)$, se tiene $2^{11e/7}>16H$. Si $b\in\{37,41\}$ y $r=2$, se tiene $2^{11e/7}>32H$. Las dos comparaciones dan $U/a>8H/17$. Como $a\ge17$ y $H\ge9$, llegamos a

\[
m=a(U/a-1)>8H-17>6H>N.
\]

Esto cierra el sector negativo por exhaustividad del decodificador y contradicción de precio en cada clase. La prueba cubre fuentes positivas impares con $M\le J+3$ y las 16 parejas indicadas. Los casos positivos se auditaron antes. La activación para cada semilla y las fuentes con $M>J+3$ permanecen abiertas.

## Por qué importa el presupuesto

Para el representante con $q=721$, $(p,p')=(4,5)$ y $J+3=5052$, la fuente $m=(2N-1)/3<N$ es impar y llega primero a $N$. El trazado dirigido alcanza $W$ desde $m$ en 5059 retornos impares y 7948 divisiones. Este caso está fuera del presupuesto y muestra que la exclusión no se puede extender a todos los relojes impares.

## Reproducción

Ejecutar `python3 -B verify_negative.py` y comparar el resultado con [EVIDENCIA.json](EVIDENCIA.json). La ejecución con `-BO` da el mismo resultado. La prueba y el verificador se reconstruyeron sin el paquete remoto. El resultado es una exclusión de papel con aritmética exacta para el presupuesto indicado.
