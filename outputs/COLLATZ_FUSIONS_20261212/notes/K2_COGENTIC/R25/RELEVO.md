# RELEVO COLLATZ · Cogentic–K2, reserva 25

**Prueba exacta en papel.** El corte histórico alcanza \(Y(c)\) en toda la reserva 25 y \(c\) es menor y elegible. El contraste fijado de los antecedentes \(X(a)\) y \(X(c)\), con relojes 75 y 43, termina en un **STOP** en la subprogresión contrastada.

## Guarda, origen y fuente

Con \(h=55+512p\), \(t=29+256h\) y \(b=131665394+1162261467h\), se cumple
\[
b+1=512(125109465+1162261467p).
\]
La reserva exacta 25 equivale a \(p=56741+2^{17}s\). En esa clase, \(b+1=2^{25}(1006286667+2324522934s)\) tiene cofactor impar y \(t=7437170461+2^{34}s\).

El original y la fuente son
\[
\begin{aligned}
a&=\operatorname{originalIndex}(t)=4263796224349549688+9849372385059274752s,\\
c&=6566745598674+61004779879896p=3461478781910777610+7996018508417728512s.
\end{aligned}
\]
Se tiene \(a\equiv308\pmod{324}\), luego \(a\) tiene rango uno y es `Eligible65`. La diferencia \(a-c\) tiene término constante y pendiente positivos. Como \(c\equiv18\pmod{24}\), \(c\) tiene rango dos y es `Eligible0`. El residuo \(t\equiv29\pmod{256}\) separa K2Transfer16, la fuente larga y todo \(r=5\), que incluye D12. La reserva exacta separa R26. Las familias de Monks tienen \(32768\mid t\). Para las filas D2 151 y 379, los residuos de \(a\) son 42104 y 373880 respecto de sus módulos 165888 y 2654208, frente a 30764 y 100100. [Relevo de R26](../R26/RELEVO.md) · [Residual Base65 vigente](../../../lean/CollatzResidualK2R26.lean)

## Identidad afín y contraste

Para \(k=7109931200+62762119218h\), el original \(Y(a)\) llega a \(Y(k)\) con libro \((25,15,157852012)\). Desde ese mismo corte, siete pasos llevan a \(Y(c)\) con libro \((7,5,454)\). Los cocientes de las pendientes de entrada por \(2^{25}\) y \(2^7\) son \(2^{27}3^{10}\) y \(2^{20}3^{25}\), respectivamente, lo que levanta ambos libros a toda la reserva 25. El libro compuesto \((32,20,53591751044)\) y \(Y(i)=9X(i)+2\) dan
\[
2^{32}X(c)=3^{20}X(a)+5775042806.
\]
El prefijo de \(X(a)\) llega a \(b\) con libro \((26,11,93784850)\). Si \(b+1=2^r q\), con \(q\) impar, siguen \(r\) pasos impares desde \(b\). Desde \(X(c)\) ocurren tres pasos pares. Para el paso abreviado \(T\) resulta
\[
T^{26+r}X(a)=3^r q-1,\qquad
T^3X(c)=2^{r-9}3^9q-92.
\]
Estas dos expresiones separan la reserva \(r\) de la fase del cofactor \(q\).

El único contraste usó \(p=56741+2^{40}z\), el cilindro del representante mínimo que fija los relojes 75 y 43. Los libros observados son \((75,42,105453589188767710859270)\) desde \(X(a)\) y \((43,25,415496455492768)\) desde \(X(c)\). Sus terminales afines exactos son
\[
37047654583522273+3^{50}z,\qquad
1000286673755101343+3^{53}z.
\]
El segundo excede al primero para todo \(z\ge0\). La diferencia de impares es 17 y la igualdad de pendientes exigiría 20. Queda detenido en este cilindro el puente por encuentro con estos relojes. La próxima obligación es fijar una fase de \(q\) que iguale impares y aditivos en los antecedentes antes de aplicar `Transfer c`.
