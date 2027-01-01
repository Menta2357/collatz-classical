# RELEVO COLLATZ · Otra clase para el puente de antecedentes

## Clase verificada

Para todo \(r\ge0\), sean \(p=43+2^{25}r\) y \(t=32768p\). Se conservan el índice \(u=215039+10616832t\), el original \(Y(t)=27u+20\) y el índice de la etiqueta posterior \(w=11494+18596183472p\). El puente comprueba

\[
C(X(u))\iff C(X(w)),\qquad X(i)=3i+2.
\]

## Prueba exacta

El contraste de De Bono usa el obstáculo del encuentro literal. Para que las pendientes del par de antecedentes coincidan, se necesitan 28 pasos abreviados y 15 impares adicionales en el recorrido desde \(X(u)\). Se seleccionó una sola clase con esa diferencia y con un extremo común distinto del encuentro anterior.

| Recorrido hasta \(M(r)\) | Origen | Libro abreviado \((j,s,B)\) | Reloj ordinario |
|---|---:|---|---:|
| Desde \(X(u)\) | \(44878113921023+2^{57}3^5r\) | \((57,31,186810010801021483)\) | 88 |
| Desde \(X(w)\) | \(2398907702372+2^{29}3^{20}r\) | \((29,16,699813532)\) | 45 |

En \(r=0\) ambos recorridos terminan en \(192346257287\). Los incrementos de entrada son múltiplos de \(2^{57}\) y \(2^{29}\), por lo que conservan las respectivas palabras de paridad. Al aplicar los libros, ambas pendientes son \(3^{36}\). Por tanto el encuentro físico, positivo y menor que ambos antecedentes, es

\[
F^{57}(X(u))=F^{29}(X(w))
  =M(r)=192346257287+150094635296999121r.
\]

Cada libro satisface \(2^jM=3^s X+B\) en su propio origen. El reloj ordinario cuenta \(j+s\) pasos. La comprobación de los coeficientes reproduce ambas palabras y verifica la identidad en cada paso. Comprobación independiente

## Guarda, orden y consumo

El original \(u\) cumple `LowRank` de rango 0 y `Eligible65`. El destino \(w\) cumple `LowRank` de rango 3, ya que \(w+2=8(1437+2324522934p)\). También cumple `Eligible0`. La clase \(w\equiv2\bmod4\) descarta ambos constructores de `NeighborGuard`, \(w+1\) es impar y \(w+1\equiv2\bmod3\). El orden exigido por la hipótesis local se da para toda la clase.

\[
u-w=203545+329296167504p>0.
\]

Se parte de \(C(X(u))\) y se transporta a \(C(X(w))\) por el encuentro. La hipótesis precisa para el consumo es
\[
\forall i<u,\quad
\texttt{LowRank}(i)\to\texttt{Eligible0}(i)\to\operatorname{Transfer}(i).
\]
Se aplica a \(w\) y se obtiene \(C(Y(w))\). Se reutiliza el libro padre desde el mismo \(Y(u)\) hasta \(Y(w)=R(16p)\), con \((28,15,289741037)\) y 43 pasos ordinarios. Así se concluye \(\operatorname{Transfer}(u)\). `LowResidual0` proporciona esa hipótesis local para el consumidor de la equivalencia. [Libro y consumidor padres](../../../lean/DescensoPosterior.lean)

## Disjunción y entrada para la equivalencia

La clase nueva tiene \(p\equiv3\bmod8\), mientras la clase de 95 tiene \(p\equiv7\bmod8\). Como \(u\) es inyectivo en \(p\), sus imágenes en índices también son disjuntas. La clase nueva contiene solo \(p>0\). Además, todos sus índices \(u\) son impares, mientras que las seis exclusiones anteriores y la familia K2 de fase 245 tienen índices pares. Lean verifica las siete disjunciones por paridad para todo \(u\) de esta rama. [Familias previas de Base65](../../../lean/K2DoubleShadow46R5Complement.lean)

`OtroCilindro.Covered` expresa la nueva exclusión por un testigo de la forma \(p=43+2^{25}r\). `transfer_of_covered` consume `LowResidual0` y entrega la transferencia del índice cubierto. La hoja verifica, además, el libro histórico reutilizado y el consumo con la hipótesis local estricta. [Hoja Lean](../../../lean/OtroCilindro.lean) · Auditoría de axiomas

Lean 4.21.0 compiló la hoja. Los libros y las transferencias registran solo `propext` y `Quot.sound`. La disjunción con las siete familias pares también registra `Classical.choice`. Coincidieron las 757 entradas del manifiesto de hashes antes y después. Control de los padres
