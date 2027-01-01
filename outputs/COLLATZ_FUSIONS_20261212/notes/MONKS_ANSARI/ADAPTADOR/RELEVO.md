# RELEVO COLLATZ · Adaptador de la fuente etiquetada

## Descenso posterior comprobado

Para todo \(q\ge0\), en el parámetro original \(t=2048q\) la cola común de \(Y(t)=5806073+286654464t\) y \(S(t)=5511233+272097792t\) alcanza

\[
R(q)=310358+31381059609q
     =27(11494+1162261467q)+20,\qquad
0<R(q)<S(2048q)<Y(2048q).
\]

En \(t=0\) se alcanza \(310358\). Es una etiqueta posterior y menor que la de reloj 22 de la hoja madre. En todo el cilindro, la diferencia respecto de esa etiqueta anterior es \(425304+43003674279q>0\). [Encuentro original 17/9 y etiqueta anterior](../../../lean/FuenteEtiquetada.lean)

Sea \(F\) el mapa abreviado. Un libro \((j,s,B)\) fija el extremo \(F^j(x)=z\) y la ecuación \(2^jz=3^s x+B\). El reloj ordinario suma un paso a cada impar, por lo que marca \(j+s\) y conserva el exponente \(j\) de las divisiones y el aditivo.

| Origen en \(t=2048q\) | Destino | Libro \((j,s,B)\) | Pasos ordinarios |
|---|---|---|---:|
| \(L(t)=871895+43046721t\) | \(R(q)\) | \((11,6,1729)\) | 17 |
| \(Y(t)\) | \(R(q)\) | \((28,15,289741037)\) | 43 |
| \(S(t)\) | \(R(q)\) | \((20,10,1152791)\) | 30 |

Desde \(L(0)=871895\) la palabra física es \(\texttt{OOOEEE / OOOEE}\). El incremento de \(L\) al sustituir \(t=2048q\) es \(2^{11}(43046721q)\). Por el transporte de paridad, se conserva la palabra de 11 pasos y la pendiente de salida es \(3^6\cdot43046721\). Los otros dos libros reutilizan los relojes 17 y 9 con los aditivos 86581 y 367. En cada composición se multiplica el aditivo del prefijo por \(3^6\) y se suma \(2^j\cdot1729\) para su propio reloj \(j\). Propagación afín y comprobación con el mapa ordinario

## Contraste de los antecedentes y guardas

El antecedente de \(\operatorname{Transfer}(w)\) es \(C(X(w))\), donde \(X(w)=3w+2\) y \(C(x)\) expresa que \(x\) llega a 1. Los índices se mantienen en el mismo parámetro \(t\).

| Índice | Antecedente | \(\nu_2(w+2)\) | \(\nu_2(w+1)\) | \(w\bmod81\) |
|---|---|---:|---:|---:|
| \(u=215039+10616832t\) | \(C(645119+31850496t)\) | 0 | 11 | 65 |
| \(v=204119+10077696t\) | \(C(612359+30233088t)\) | 0 | 3 | 80 |

Ambos índices cumplen \(\texttt{LowRank}\) y son \(3\bmod4\), fuera de \(\texttt{NeighborGuard}\). En ambos, \(3\mid w+1\), que falla la primera guarda de \(\texttt{Eligible0}\). La fuente tiene \(v+1=729(280+13824t)\) y también queda fuera de \(\texttt{Eligible65}\) por su fase \(80\bmod81\). Para \(u\), las guardas impar y par de Base65 se excluyen por aritmética. Así, \(\texttt{Eligible65}(u)\) equivale a la ausencia de \(\texttt{Guard}(L(t))\). Se satisface en \(t=2048q\), donde \(L(t)\equiv23\bmod64\) es incompatible con los cinco constructores de esa guarda. [Guardas de VecinosResiduals](../../../lean/VecinosResiduals.lean)

En el contraste literal, las órbitas de los dos antecedentes se encuentran en 20.

| Origen | Libro hasta 20 | Pasos ordinarios |
|---|---|---:|
| \(X(u(0))=645119\) | \((69,34,1047149426266915707529)\) | 103 |
| \(X(v(0))=612359\) | \((145,82,77421205199169828358208144236998432618359809)\) | 227 |

En \(t=2^{136}a\) quedan fijadas ambas palabras, pero las pendientes de estos dos extremos son \(2^{84}3^{39}\) y \(3^{92}\). Por tanto, ese encuentro a relojes fijos se rompe para \(a>0\). Este contraste descarta el transporte de ese libro y la prueba de admisibilidad descarta la aplicación directa de \(\texttt{LowResidual0}\) a \(v\). El cambio de foco de De Bono fue buscar un destino posterior en la cola ya compartida, donde se puede verificar la etiqueta y la desigualdad mediante una sola palabra afín. Contraste calculado con ambos orígenes

## Convergencia absoluta, mínimo etiquetado y Base0

- **Convergencia absoluta en \(t=0\).** La órbita de \(310358\) llega a 1 con libro \((93,47,1651469067465709393801996046)\) y 140 pasos ordinarios. Los totales hasta 1 desde \(Y(0)\) son \((121,62,443320556065697430325963916633022095)\) y 183 pasos ordinarios. Desde \(S(0)\) son \((113,57,1731721480232817370294494437194013)\) y 170 pasos ordinarios. Comprobación de los tres libros
- **Mínimo etiquetado en \(t=2048q\).** Si toda etiqueta positiva \(20\bmod27\) menor que \(Y(2048q)\) converge, se aplica esa hipótesis a \(R(q)\) y se transporta por el libro de 28 pasos. La convergencia absoluta para el cilindro equivale a \(C(R(q))\) en cada \(q\).
- **Transferencia de Base0.** En el subcilindro \(t=32768p\), \(q=16p\) y el índice \(w=(R(q)-20)/27\) cumple \(w+2=8(1437+2324522934p)\), \(w\equiv2\bmod4\) y \(w+1\equiv2\bmod3\). Cumple \(\texttt{LowRank}\) y \(\texttt{Eligible0}\). \(\texttt{LowResidual0}\) da \(\operatorname{Transfer}(w)\) bajo su propia premisa global. Para usarla desde el antecedente original queda por probar \(C(X(u(32768p)))\Rightarrow C(X(w))\). La hoja comprueba este consumo condicional con ambos índices explícitos.

## Evidencia Lean

La hoja comprueba las guardas, la cola de 11 pasos, su composición con los libros importados, el descenso etiquetado, la convergencia literal y el consumo condicional de Base0. La comprobación de los relojes ordinarios y el contraste de los antecedentes están en la evidencia aritmética. [DescensoPosterior.lean](../../../lean/DescensoPosterior.lean) · Registro Lean

Lean 4.21.0 compiló la hoja. La auditoría de los teoremas del relevo registra solo `propext` y `Quot.sound`. Coincidieron los 244 hashes de archivos padres antes y después, incluido el módulo compilado del encuentro 17/9. Manifiesto · Control posterior
