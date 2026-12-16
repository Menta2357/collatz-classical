# RELEVO COLLATZ · Puente en \(p\equiv1\bmod8\)

## Contraste exacto en \(p=1\)

Sobre el mapa abreviado \(F\), los antecedentes son \(X(u)=645119+2^{32}\cdot3^5p\) y \(X(w)=34484+2^4\cdot3^{20}p\). Se conserva \(t=32768p\) y \(Y(u)=27u+20\). Para que dos prefijos físicos coincidan como funciones afines de \(p\), sus diferencias de reloj y de impares deben ser \((28,15)\).

En \(p=1\), el primer punto común es 20. Hasta la primera llegada a 1 de ambos brazos, todos los puntos comunes son \(20,10,5,8,4,2,1\), con diferencias de reloj e impares \((177,109)\). Los libros \((j,s,B)\) al primer encuentro son \((302,168,13360948161882653922856281666397611982250399415605024619609739543066391914328497207213345313)\) desde \(1043677698047\) y \((125,59,62391673153600580120805401835631440340)\) desde \(55788584900\). Los relojes ordinarios son 470 y 184.

Las vueltas posteriores de \(1\leftrightarrow2\) añaden \((2,1)\) a cualquiera de los dos libros. En toda coincidencia física del caso \(p=1\) se preserva \(\Delta j-2\Delta s=-41\), frente al valor requerido \(-2\). Esto bloquea la extensión afín con dos palabras fijas a través de \(p=1\). La comprobación de De Bono cambió el punto de encuentro y probó un solo candidato adicional, \(p=89\), señalado por el filtro previo de pendientes. Certificado aritmético del contraste y del candidato

## Activación y prueba exacta

Para todo \(r\ge0\), se activa \(p=89+2^{52}r\), equivalentemente \(p\equiv89\bmod 2^{52}\). Esta clase está en \(p\equiv1\bmod8\).

| Brazo | Origen de la progresión | Libro abreviado \((j,s,B)\) | Reloj ordinario |
|---|---:|---|---:|
| \(X(u)\) | \(92887258355711+2^{84}3^5r\) | \((84,45,13647159167782134175780691)\) | 129 |
| \(X(w)\) | \(4965181021508+2^{56}3^{20}r\) | \((56,30,50858245017778652)\) | 86 |

En \(r=0\) ambos brazos llegan a \(14187078479\). Los incrementos son múltiplos de \(2^{84}\) y \(2^{56}\), por lo que fijan cada palabra física. Tras aplicar su propio libro \(2^jM=3^sX+B\), las pendientes son \(3^{45+5}=3^{30+20}=3^{50}\). Así se obtiene
\[
F^{84}(X(u))=F^{56}(X(w))
  =14187078479+717897987691852588770249r.
\]
El extremo es positivo y menor que ambos antecedentes. El encuentro da \(C(X(u))\iff C(X(w))\). Verificación de las dos palabras y los aditivos

## Guarda, orden y disjunción

El original \(u=215039+10616832t\) cumple `LowRank` de rango 0 y `Eligible65`. La fuente \(w=11494+18596183472p\) cumple `LowRank` de rango 3 y `Eligible0`. En efecto, \(w+2=8(1437+2324522934p)\), \(w\equiv2\bmod4\) y \(w+1\equiv2\bmod3\). En toda la clase nueva se tiene \(u-w=203545+329296167504p>0\).

Con \(C(X(u))\), el encuentro acredita \(C(X(w))\). La hipótesis de transferencia para los índices menores que \(u\) con `LowRank` y `Eligible0` se aplica en \(w\) y produce \(C(Y(w))\). Se recupera \(C(Y(u))\) por el recorrido padre desde el mismo original, con libro \((28,15,289741037)\) y 43 pasos ordinarios. `LowResidual0` implica la hipótesis local y basta para retirar la clase de Base65. [Libro padre](../../../lean/DescensoPosterior.lean)

Las imágenes de \(p=89+2^{52}r\), \(p=95+2^{24}r\) y \(p=43+2^{25}r\) son disjuntas porque \(u\) es inyectivo en \(p\) y las clases tienen residuos \(1,7,3\bmod8\). Los índices de las otras nueve exclusiones de `CollatzResidualEleven` son pares, mientras los índices \(u\) de esta rama son impares. `outside_eleven` entrega ambas comprobaciones contra las definiciones de la equivalencia ya compilada. [Once exclusiones](../../../lean/CollatzResidualEleven.lean)

## Entrega para la fusión

`MonksResiduoUno.Covered` identifica los índices de la clase. `transfer_of_covered` da su transferencia bajo `LowResidual0`. Lean comprueba la activación, los libros abreviados, la disjunción, el libro histórico y el consumo de la fuente menor. El contraste en \(p=1\) y los relojes ordinarios constan como aritmética exacta en el registro separado. [Hoja Lean](../../../lean/MonksResiduoUno.lean) · Registro Lean

Lean 4.21.0 compiló la hoja. Los libros y las transferencias registran solo `propext` y `Quot.sound`. La disjunción con las once exclusiones registra además `Classical.choice`. Coincidieron las 786 entradas del manifiesto de hashes antes y después. Control de los padres
