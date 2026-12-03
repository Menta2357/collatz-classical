# Cobertura hasta J+9 retornos impares

En la familia $q=721+486\ell$, $\ell\ge0$, ponemos

\[
J=7q+2,\qquad K=J+3,\qquad H=2^{11q-1},\qquad N=(4096H-4633)/729.
\]

Sea $p=\nu_2(3^{J+2}-139)\in\{4,5,6,7\}$, $c=417-2^p$, $p'=\nu_2(3^K-c)$, $W=(3^K-c)/2^{p'}$ y $(L_*(4),L_*(5),L_*(6),L_*(7))=(11,10,9,12)$. Para cada una de las 16 parejas $p+1\le p'<L_*(p)$ y cualquier reloj binario, **ningún impar positivo $m<N$ alcanza $W$ en $M\le J+9$ retornos acelerados**. Para $q=721$ una fuente menor llega en $J+10$, así que $J+9$ es el máximo presupuesto uniforme de exclusión para este enunciado. [Prueba hasta $J+7$](../COVERAGE_FOUR/RESULTADO.md)

## Precios para los dos valores nuevos

Queda $d=M-K\in\{5,6\}$. Conservamos los $p'$ pasos finales. El recorte de la prueba anterior quita exactamente los pasos hasta la $d$-ésima arista impar, inclusive. Si el sufijo usa $r$ aristas impares, antes del sufijo quedan $s$ pasos desde $X$ con exactamente $e=K-r$ aristas impares. Sus libros dan $X=2^s-a$, con $a\in\mathbb Z_{>0}$ y $G^s(a)=b$, donde $G(x)=x/2$ si $x$ es par y $G(x)=(3x-1)/2$ si es impar.

Durante el prefijo quitado, una arista impar multiplica $x+1$ por $3/2$. En una arista par, $x\ge4$: llegar a 2 llevaría a 1 y el resto de la caminata quedaría en $\{1,2\}$, mientras $W>1$ por la desigualdad del reloj corto de la prueba negativa original. La arista par multiplica $x+1$ por $(x+2)/(2x+2)\le3/5$. Con $z$ aristas pares quitadas y $m+1\le N$ obtenemos

\[
X+1\le(3/2)^d(3/5)^z N
<\frac{4096}{729}(3/2)^d(3/5)^zH. \tag{1}
\]

El techo es a lo sumo $64H$. Para una sombra con terminal $b$ no periódico, el mismo producto por impares distintos da $X+1\ge2^s/a\ge3^{J-8}/[401(J+4)]>65H$. La mejora a $65H$ se comprueba en $q=721$ y persiste por la monotonía ya demostrada. Para fases periódicas, si $d=5$ y $z\ge1$, el techo en (1) es a lo sumo $(128/5)H$. Si $d=6$ y $z\ge2$, es a lo sumo $(576/25)H$. Ambos son menores que $(256/9)H$, que las cotas periódicas de la prueba anterior ya excluyen.

## Fases periódicas con cero o una arista par

En las tres fases $(b,r)=(17,3),(37,2),(41,2)$, la prueba anterior da $2^s/a>\gamma_b H$, con $\gamma_b=19L_b/(20b)$, $L_{17}=17$ y $L_{37}=L_{41}=52$. En particular, $X+1>a(\gamma_b H-1)+1$ y $\gamma_b H>1$. Para cada fase y techo $CH$ restante, basta un umbral $A$ con $(A\gamma_b-C)81>A-1$ para excluir todo $a\ge A$. El verificador comprueba ese margen y la pendiente positiva en los nueve casos.

| $(d,z)$ | $C$ | Umbrales $A$ para $b=17,37,41$ |
|---|---:|---|
| $(5,0)$ | $128/3$ | $46,33,36$ |
| $(6,0)$ | $64$ | $69,49,54$ |
| $(6,1)$ | $192/5$ | $42,30,33$ |

Para cada $a<A$, el verificador reutiliza la función de primer acceso a $b$, incluyendo entradas pares. Sean $s_0,h_0$ los números de pasos totales e impares hasta ese acceso. El reloj exacto impone $h_0\equiv 5-r\pmod7$ y

\[
s=s_0+11\left(q+\frac{5-r-h_0}{7}\right),\qquad X+1=2^s-a+1. \tag{2}
\]

Como $2^{486}\equiv1\pmod{729}$ y $q$ aumenta de 486 en 486, el residuo de (2) módulo $3^d$ es el mismo que en $q=721$.

Con $z=0$, deshacer las $d$ aristas impares obliga a $X+1\equiv0\pmod{3^d}$. Para $d=5$, los únicos candidatos pequeños compatibles con el reloj son $a=31,23,25$ en sus respectivas fases, con residuos $122,130,128$ módulo 243. Para $d=6$, el único residuo cero bajo los umbrales es $(b,r,a,s_0,h_0)=(17,3,62,5,2)$. En ese caso $s=11q+5$ y $X+1=64H-61$. Deshacer las seis aristas impares fija $m+1=(2/3)^6(64H-61)=(4096H-3904)/729=N+1$. Esa entrada es $N$ y queda fuera de $m<N$.

Con $(d,z)=(6,1)$ la arista par está después de $i$ impares, $1\le i\le5$, porque el inicio $m$ es impar y el recorte termina inmediatamente después del sexto impar. La fórmula exacta del prefijo es

\[
X+1=\frac{3^6}{2^7}(m+1)+\frac{3^{6-i}}{2^{7-i}},
\quad
X+1\equiv2^{i-7}3^{6-i}\pmod{729}.
\]

Los cinco residuos, en orden de $i$, son $243,162,594,639,183$. Para las tres fases, los candidatos pequeños compatibles con el reloj tienen residuos $365,373,371$. Con esto se agotan los casos de (1).

## Control exacto de frontera

En $q=721$, el verificador reconstruye $p=4$, $p'=5$, $J=5049$ y reproduce la caminata acelerada $T^{5058}(N)=W$, con 7947 divisiones por dos. La fuente $m=(2N-1)/3$ es un impar positivo menor que $N$ y su primer retorno tiene valoración uno y termina en $N$. Así $T^{5059}(m)=W$, con 7948 divisiones. El contraejemplo usa una de las 16 parejas negativas y refuta una extensión uniforme a $J+10$.

## Reproducción

Ejecute `python3 -B verify_excess_six.py` desde esta unidad. El verificador fija por SHA-256 la unidad $J+7$, reproduce su evidencia y agrega las comparaciones de precio, residuos y el único control de frontera. Acepte las rutas explícitas con `--four-dir RUTA --negative-dir RUTA` si las unidades se extrajeron en distintos directorios. La prueba es de papel con verificación aritmética exacta en Python. [Verificador](verify_excess_six.py) · [Evidencia](EVIDENCIA.json)

`NO_DENSITY_THEOREM` · `NO_RHO_CERTIFICATE` · `NO_ALMOST_ALL` · `NO_GLOBAL_COLLATZ_CLAIM`
