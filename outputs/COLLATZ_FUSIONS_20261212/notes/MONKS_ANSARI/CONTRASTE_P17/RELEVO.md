# RELEVO COLLATZ · Contraste \(p=17\)

## STOP exacto del puente afín

Para el productor fijado, \(t=32768p\), \(u=215039+10616832t\), \(w=11494+18596183472p\) y \(X(i)=3i+2\). En \(p=17\) se tiene \(t=557056\), \(u=5914170181631\) y \(w=316135130518\). Los antecedentes confluyen por primera vez en 20.

| Origen | Pasos abreviados | Impares | Aditivo | Pasos ordinarios |
|---|---:|---:|---:|---:|
| \(X(u)=17742510544895\) | 200 | 101 | 4706487596611147949948133293052290878139840518077334573822835 | 301 |
| \(X(w)=948405391556\) | 183 | 93 | 21702798496016513562729372954960228572118818054282022772 | 276 |

El cómputo entero comprueba cada libro \(2^jz=3^sX+B\) y la intersección completa hasta la primera llegada a 1 de ambos brazos, en los relojes 206 y 189. La intersección es \(20,10,5,8,4,2,1\), con \((\Delta j,\Delta s)=(17,8)\) en todos esos puntos. Después, una vuelta de \(1\leftrightarrow2\) cambia un libro por \((2,1)\) en reloj e impares. Por tanto, en cada coincidencia física de \(p=17\) se mantiene \(\Delta j-2\Delta s=1\).

En toda progresión no trivial de \(p\) que contiene 17, la pendiente inicial tiene factores \(2^{32}3^5\) en \(X(u)\) y \(2^4 3^{20}\) en \(X(w)\), además del mismo incremento de \(p\). Igualar las pendientes después de dos palabras fijas exige \((\Delta j,\Delta s)=(28,15)\), cuyo invariante vale \(-2\). La diferencia entre \(1\) y \(-2\) bloquea cualquier par de palabras fijas que deba confluir también en el representante 17. El STOP de \(p=1\) sigue sustentado por su propio invariante \(-41\). Verificador entero · Libros y palabras comprobados · [Contraste de \(p=1\)](../RESIDUO_1_MOD8/RELEVO.md)

## Contraste con la criba de Angeltveit

Angeltveit escribe en el lema 2.7 que, para \(m=T^k(n)\equiv2\bmod3\), «the path of \(n\) joins the path of \((2m-1)/3\)». La criba compara ese predecesor con \(n\), y el lema 2.3 determina la pendiente del extremo al fijar los bits del prefijo. En el representante 17 se cumple el test en ambos brazos con \(m=20\) y predecesor impar 13. [Angeltveit, `2, lemas 2.3 y 2.7](https://arxiv.org/html/2602.10466v1#S2.SS3)

Las dos palabras del primer encuentro quedan fijas en \(p=17+2^{179}a\). Para congelar los bits de ambos orígenes, los relojes requieren respectivamente \(200-32=168\) y \(183-4=179\) bits de \(p\). Los extremos físicos son
\[
M_u(a)=20+2^{11}3^{106}a,\qquad
M_w(a)=20+3^{113}a,\qquad
M_w(a)-M_u(a)=139\cdot3^{106}a.
\]
Los dos extremos son estrictamente menores que sus propios antecedentes y conservan la etiqueta \(20\bmod27\). Ambos predecesores impares siguen siendo enteros y menores que sus respectivos extremos. La criba obtiene dos reducciones individuales. Para \(a>0\), los predecesores difieren por \(278\cdot3^{105}a\) y ambos son \(13\bmod27\). En particular, su fase \(1\bmod3\) los deja fuera de la forma \(X(i)=3i+2\). Verificación simbólica de los incrementos

## Guarda de etiqueta y premisa de Base0

La etiqueta \(20\bmod27\) tiene la suficiencia de Monks y coautores. Con una hipótesis de convergencia para etiquetas menores, los dos extremos anteriores se pueden consumir por separado. El criterio de Ansari usa un encuentro con una fuente estrictamente menor cuya convergencia está disponible en la inducción. Aquí el criterio de etiqueta y la hipótesis `LowResidual0` tienen premisas distintas. [Monks et al., teorema 6.4](https://arxiv.org/pdf/1204.3904#page=22) · [Ansari, definición 1.3 y proposición 1.2](https://nntdm.net/papers/nntdm-31/NNTDM-31-3-471-480.pdf#page=3)

La fuente histórica \(w\) conserva el rango 3 y `Eligible0`. Se cumple \(w+2=8(1437+2324522934p)\), \(w\equiv2\bmod4\), \(w+1\equiv2\bmod3\), y el precio es \(u-w=203545+329296167504p>0\). `LowResidual0` entrega \(C(X(w))\Rightarrow C(Y(w))\). Se conserva \(Y(u)\to Y(w)\) con libro \((28,15,289741037)\) y 43 pasos ordinarios. Para usar estos libros desde \(C(X(u))\), la obligación sigue siendo \(C(X(w))\). La identidad de pendientes falla antes de tener una clase candidata para cotejar con las exclusiones 95, 43, 89, R26 y P2-H0. [Libro y guarda de la fuente histórica](../../../lean/DescensoPosterior.lean)

Resultado de esta ronda en papel y aritmética exacta. La reproducción usa solo las dos órbitas del representante 17.
