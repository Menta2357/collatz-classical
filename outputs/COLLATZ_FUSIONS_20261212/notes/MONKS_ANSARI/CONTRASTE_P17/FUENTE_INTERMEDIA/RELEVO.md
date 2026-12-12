# RELEVO COLLATZ · BLOQUEADO

## Enunciado e hipótesis

En \(p=17+2^{179}a\), \(a\in\mathbb N\), se conservan \(t=32768p\), \(u=215039+10616832t\), \(w=11494+18596183472p\) y el recorrido \(Y(u)\to Y(w)\). Aquí \(X(i)=3i+2\), \(Y(i)=27i+20\), \(F\) es el mapa abreviado y \(C(x)\) expresa que la órbita de \(x\) llega a 1.

El objetivo es obtener \(C(X(w))\) desde \(C(X(u))\) y `LowResidual0`. Para el ensayo basta la versión local de esa premisa, \(\forall i<u,\ \texttt{LowRank}(i)\to\texttt{Eligible0}(i)\to\operatorname{Transfer}(i)\). El certificado padre da \(w<u\), rango 3, `Eligible0` y el libro \((28,15,289741037)\) desde \(Y(u)\) hasta \(Y(w)\), con 43 pasos ordinarios. [Certificado padre](../../../../lean/DescensoPosterior.lean)

## Fuente única y recorrido comprobado

Se fija el terminal derecho del relevo anterior, \(M_w(a)=20+3^{113}a=F^{183}(X(w))\). El lema 2.7 de Angeltveit usa el predecesor impar \((2m-1)/3\) cuando \(m\equiv2\bmod3\). En la criba externa el predecesor se consume mediante convergencia de enteros menores. Aquí se usa la identidad de órbita para construir una fuente en el dominio de Base0. [Angeltveit, lemas 2.6 y 2.7](https://arxiv.org/html/2602.10466v1#S2.SS3)

Su predecesor es \(P(a)=13+2\cdot3^{112}a\), con \(0<P(a)<M_w(a)<X(w)\) por comparación de los coeficientes. Para restaurar la etiqueta \(20\bmod27\) se escoge la menor potencia de dos que lleva \(13\) a 20 módulo 27, \(2^{17}\). Resulta

\[
Y(v)=2^{17}P(a),\qquad v(a)=63108+2^{18}3^{109}a.
\]

La palabra física desde \(Y(v)\) hasta \(M_w\) consiste en 17 pares y un impar. El libro es \((18,1,131072)\) y el reloj ordinario es 19. El otro libro hasta \(M_w\) parte de \(X(w)\) y conserva \((183,93,21702798496016513562729372954960228572118818054282022772)\), con 276 pasos ordinarios. La congruencia selecciona una etiqueta del conjunto suficiente de Monks. Para consumir `LowResidual0` hace falta la convergencia del antecedente \(X(v)\) de la fuente. [Monks et al., teorema 6.4](https://arxiv.org/pdf/1204.3904#page=22) · [Libros del terminal derecho](../RELEVO.md)

En todo el cilindro, \(0<v<w<u\). El término constante de \(v\) es menor que el de \(w\) y sus pendientes comparan por \(2^{165}>3^{90}\). Además \(v\equiv0\bmod4\), \(v+1\equiv1\bmod3\) y \(v+1\) es impar. El rango de \(v\) es 1. Para la guarda de vecinos, sea \(A=v/4\). Se tiene \(\nu_2(9A+1)=1\) y \((9A+1)/2\equiv5\bmod8\). El único exponente de reserva posible en el brazo \(v=4A\) es cero, y su cofactor falla la clase requerida \(1\bmod8\). El brazo \(v=4A+1\) cae fuera por fase. Así se verifica `Eligible0` para la fuente ensayada. [Definición de las guardas](../../../../lean/VecinosResiduals.lean)

## Primera falsación exacta

El eslabón que esta fuente debe aportar es \(C(X(u))\Rightarrow C(X(v))\). En \(a=0\), ambos antecedentes confluyen en 20.

| Origen | Libro abreviado hasta 20 \((j,s,B)\) | Reloj ordinario |
|---|---|---:|
| \(X(u)=17742510544895\) | \((200,101,4706487596611147949948133293052290878139840518077334573822835)\) | 301 |
| \(X(v)=189326\) | \((91,49,4212016765499316588792914902)\) | 140 |

Las órbitas llegan por primera vez a 1 con relojes e impares \((206,102)\) y \((97,50)\). En cualquier encuentro literal se puede prolongar cada brazo con la misma cola hasta 1. Las vueltas adicionales del ciclo \(1\leftrightarrow2\) añaden \((2,1)\) a un brazo. Por eso cada encuentro literal tiene \(\Delta j-2\Delta s=5\), donde las diferencias se toman de \(X(u)\) respecto de \(X(v)\).

Las pendientes de entrada son \(2^{211}3^5\) y \(2^{18}3^{110}\). Para dos palabras fijas con la misma salida afín se requiere \((\Delta j,\Delta s)=(193,105)\), cuyo invariante vale \(-17\). Este desacuerdo falsifica la entrada a la fuente ensayada en cualquier progresión que contenga \(a=0\) y fije ambas palabras. En particular, al congelar las palabras del primer encuentro en \(a=2^{73}b\), los extremos son \(20+2^{84}3^{106}b\) y \(20+3^{159}b\). [Angeltveit, lema 2.3](https://arxiv.org/html/2602.10466v1#S2) · Registro exacto

## Próximo paso exacto

El recorrido desde \(Y(v)\) hasta \(M_w\) y el libro histórico \(Y(u)\to Y(w)\) están disponibles. Queda aportar un puente que use \(C(X(u))\) y las transferencias menores de Base0 para llegar a \(C(X(w))\). Para otra fuente afín con pendiente \(D\) en \(X(v)\), el primer filtro de una entrada por dos palabras fijas es que el encuentro literal tenga \(\Delta j-2\Delta s=211-\nu_2(D)-2(\nu_3(D)-5)\). Ese test precede al levantamiento de los libros y se combina con la exigencia de un recorrido desde \(Y(v)\) que alcance la órbita de \(X(w)\).

Recibo de papel y aritmética exacta. La reproducción usa la única fuente \(v(a)\), el productor fijado y el verificador padre. Verificador local · Salida reproducida
