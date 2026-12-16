# RELEVO COLLATZ · BLOQUEADO

## Enunciado e hipótesis

Se fija \(p=17+2^{179}a\), \(a\in\mathbb N\), con \(t=32768p\), \(u=215039+10616832t\), \(w=11494+18596183472p\), \(X(i)=3i+2\) y \(Y(i)=27i+20\). El objetivo es \(C(X(u))\Rightarrow C(X(w))\) bajo las transferencias menores de Base0. Se conservan \(w<u\), `Eligible0` de \(w\) y \(Y(u)\to Y(w)\) con libro \((28,15,289741037)\) y 43 pasos ordinarios. [Certificado padre](../../../../lean/DescensoPosterior.lean)

En el mapa abreviado \(F\), los libros \((j,s,B)\) fijan \(2^j z=3^s x+B\). Se reutilizan los dos recorridos del productor en este mismo cilindro.

| Origen | Terminal | Libro \((j,s,B)\) | Pasos ordinarios |
|---|---|---|---:|
| \(X(u)\) | \(M_u(a)=20+2^{11}3^{106}a\) | \((200,101,4706487596611147949948133293052290878139840518077334573822835)\) | 301 |
| \(X(w)\) | \(M_w(a)=20+3^{113}a\) | \((183,93,21702798496016513562729372954960228572118818054282022772)\) | 276 |

[Libros y contraste fijados](../RELEVO.md)

## Lema de compatibilidad

Para un entero literal \(z\) que llega a 1, sea \(I(z)=j-2s\) hasta su primera llegada. Dos órbitas que se encuentran literalmente conservan la diferencia de \(I\) en cualquier encuentro. Hasta el ciclo se puede añadir a ambos brazos la misma cola hacia 1. En el ciclo \(1\leftrightarrow2\), cada vuelta añade \((2,1)\) y preserva \(I\).

Supóngase que \(X(v(a))=b+2^c3^d a\) con \(c,d\ge0\), que \(b\) llega a 1 y que se comparan dos palabras fijas desde el mismo valor de \(a\). La pendiente de \(X(u)\) es \(2^{211}3^5\) y \(I(X(u(0)))=206-2\cdot102=2\). La igualdad afín exige \((\Delta j,\Delta s)=(211-c,d-5)\). El criterio exacto para que exista un encuentro por palabras fijas en algún cilindro refinado \(a=2^h b'\), \(h,b'\in\mathbb N\), es

\[
2-I(X(v(0)))=(211-c)-2(d-5).
\]

La necesidad procede de las pendientes y del encuentro literal. Para la suficiencia se toman ambos libros hasta 1 en \(a=0\), y se añaden vueltas \(1\to2\to1\) a uno de ellos hasta obtener \(\Delta s=d-5\). La igualdad del invariante fuerza entonces \(\Delta j=211-c\). Si los relojes resultantes son \(j_u,j_v\), basta \(h=\max(0,j_u-211,j_v-c)\) para congelar ambas palabras. Los extremos levantados tienen constante 1 y la misma pendiente. La conclusión es un encuentro en el cilindro refinado. El dominio exige la llegada a 1 de los dos representantes literales y pendientes con los factores dados. [Angeltveit, lema 2.3](https://arxiv.org/html/2602.10466v1#S2)

En particular, si una palabra física desde \(Y(v)\) hasta \(M_w\) tiene reloj \(k\) y \(q\) impares, \(Y(v)=9X(v)+2\) impone \(c=k\) y \(d=111-q\). Como \(I(20)=4\), el desfase entre el invariante observado y el requerido se reduce a

\[
\mathcal D=I(Y(v(0)))-I(X(v(0)))-1.
\]

Esta identidad permite filtrar la entrada a la fuente antes de probar `LowRank` y `Eligible0`. El lema externo transporta palabras y compara órbitas. `LowResidual0` consume únicamente transferencias en sus índices admisibles, una vez acreditada la convergencia del antecedente.

## Contraste único y primera falsación

La regla de Angeltveit proporciona al terminal \(M_w\equiv2\bmod3\) el predecesor impar \(P(a)=(2M_w(a)-1)/3=13+2\cdot3^{112}a\). Para que \(2^e P(a)\equiv20\bmod27\) se requiere \(e\equiv17\bmod18\). Se fijó la primera profundidad mayor que la previamente ensayada, \(e=35\). [Angeltveit, lemas 2.6 y 2.7](https://arxiv.org/html/2602.10466v1#S2.SS3)

La fuente resultante es \(v(a)=16543577732+2^{36}3^{109}a\), con \(X(v(0))=49630733198\). Desde \(Y(v)=2^{35}P(a)\), la palabra de 35 pares y un impar llega a \(M_w\) con libro \((36,1,34359738368)\) y 37 pasos ordinarios. En el representante \(a=0\), el único contraste de órbita tiene estos libros.

| Origen | Destino literal | Libro \((j,s,B)\) | Pasos ordinarios |
|---|---|---|---:|
| \(X(v(0))\) | 20 | \((166,85,88107975579336136652299731443594794938238191715766)\) | 251 |
| \(X(v(0))\) | 1 | \((172,86,638468345894719557017042511506152837846633306149154)\) | 258 |

Así, \(I(X(v(0)))=0\), el invariante observado es \(2\) y el requerido es \(-35\). El desfase vale **37**, frente al **22** del recibo anterior. Esto refuta la invariancia del desfase al aumentar la profundidad dentro de esta familia de preimágenes. También falsifica el encuentro afín para esta fuente en todo refinamiento por palabras fijas que contenga \(a=0\). Por ejemplo, al fijar las palabras 200 y 166 en \(a=2^{130}b'\), los extremos son \(20+2^{141}3^{106}b'\) y \(20+3^{195}b'\). El ensayo se detiene en el filtro de pendientes, antes de la elegibilidad. [Desfase anterior](../FUENTE_INTERMEDIA/RELEVO.md) · Registro exacto

## Próxima obligación

Para esta selección \(Y(v)=2^eP\), el siguiente certificado necesita un exponente permitido \(e\) cuyo antecedente literal satisfaga \(I(X(v(0)))=e+2\). Entonces corresponde verificar \(v<u\), `LowRank` y `Eligible0`, y aplicar el lema para obtener los relojes y el refinamiento físico antes de consumir `LowResidual0`.

Recibo de papel y aritmética exacta. La reproducción evalúa una sola fuente y reutiliza el libro literal padre. Verificador local · Salida reproducida
