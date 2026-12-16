# RELEVO COLLATZ · BLOQUEADO

**Delta en papel.** En el resto pesado \(B_p(X,Y)\), con \(J'=\lfloor(19/16)\log_2 X\rfloor\) y \(k(X)=k(Y)\), se puede pagar a la tasa pedida toda pareja en la que al menos uno de los dos historiales desde el segundo destino permanece por encima de \(K=\lceil(\log X)^{3+2p}\rceil\) antes del encuentro. El resto exacto, hasta constantes y un error \(O((\log X)^{-2p})\), es un producto de dos masas cuyos originales ya visitaron \([1,K]\) antes de unirse. La reducción es uniforme en los umbrales \(Y\) del dominio previo. [Definición de \(B_p\)](../RELEVO_COLLATZ.md#siguiente-desigualdad-necesaria)

**Primera obligación.** Acotar el producto ponderado de las dos fibras vivas después de sus primeras entradas reales en \([1,K]\). R21 permite excluir en cada fibra la entrada con sufijo acreditado dentro del plazo restante. El libro afín controla la subclase que permanece por encima de \(K\). Una visita a \([1,K]\) deja fuera de alcance la cota del aditivo obtenida con ese piso.

## Dominio y masa en intervalos cortos

Fijamos \(p>0\). Se conservan el conjunto de triples pesados \((\ell,t,u)\) de \(B_p\), la lectura \(q_\ell=8\ell-1\), el reloj común \(k(X)=k(Y)\), los dos cargos por timeout y la cohorte original \(I_1(X)\). Se escribe \(\omega_N=1/(NZ_1(X))\) y \(m_\ell\) es la masa de los originales asignados a su banda antes de filtrar la supervivencia. En cada triple las dos preimágenes vivas son \(2u\) y \(b(u)=(2u-1)/3\). Cada original se pesa a través de su propio segundo destino \(z=z(N)\) y sus libros. [Primer encuentro y libros separados](../../../FRANJA_SEIS/COALESCENCIA/RELEVO_COLLATZ.md#hipótesis-y-descomposición-exacta)

Sea \(Q_X(I)\) la masa de originales retenidos cuyo segundo destino está en un intervalo positivo \(I=[a,b]\), al que se puede aplicar cualquier recorte adicional de originales. Para una palabra de entrada de longitud \(s\le h=\lfloor\log_2 X/64\rfloor\) y una palabra posterior de longitud \(k=\lfloor\log_2 X/16\rfloor\), escribimos \(r=s+k\), \(A=A_w+A_v\), \(B=3^kB_w+2^{A_w}B_v\) y \(f=2^{-A}B\). El peso por original en esa celda es

$$
\frac{3^r2^{-A}}{Z_1(X)(z-f)} .
$$

Los destinos de la celda están en una progresión de paso \(2\cdot3^r\). En toda celda retenida se tiene \(f\le X^{1/8}\) y \(z\ge \frac12 X^{77/80}\), por las cotas del libro de COALESCENCIA. Para \(X\) grande, \(1/(z-f)\le2/z\). En una progresión de paso \(2\cdot3^r\), la suma de \(1/z\) sobre \(I\) y \(z\ge\frac12 X^{77/80}\) está acotada por

$$
\frac{\log(b/a)}{2\cdot3^r}+O(X^{-77/80}),
$$

por comparación con la integral de \(1/z\) y el primer punto de la progresión. La cota vale también en los extremos y al recortar la progresión física. Al sumar sobre palabras, \(\sum_{|w|=s}2^{-A_w}\le1\) y \(\sum_{|v|=k}2^{-A_v}\le1\). El término integral lleva \(O(h/Z_1(X))=O(1)\). El error lleva \(O(3^{h+k}/(Z_1(X)X^{77/80}))\). Se obtiene la cota de intervalo

$$
\boxed{\displaystyle
Q_X([a,b])\le C\log(b/a)+C\frac{X^{-67/80}}{Z_1(X)} .
}
$$

La suma se hace sobre las preimágenes reales. La cota vale en la parte común del par de umbrales por restricción a la cohorte retenida a \(X\). El resultado de COALESCENCIA para un destino puntual queda como caso degenerado. [OCUPACIÓN LARGA, progresiones posteriores](../../../OCUPACION_LARGA/RELEVO_COLLATZ.md#residuo-y-peso-del-tramo-siguiente) · [COALESCENCIA, libro y rango](../../../FRANJA_SEIS/COALESCENCIA/RELEVO_COLLATZ.md#cotas-para-coincidencias-iniciales-y-encuentros-tempranos)

## Restricción de los historiales altos

A partir de \(z\), consideramos una trayectoria viva \(z_i=T^i(z)\) hasta el encuentro en \(u=z_t\). Sea \(j\) el número de entradas impares en los \(t\) pasos Terras. El libro afín, con la misma composición física usada en F3, admite la forma exacta

$$
2^t u=3^j z+b_t=3^j z\,P,\qquad
P=\prod_{\substack{0\le i<t\\ z_i\ {\rm impar}}}
             \left(1+\frac{1}{3z_i}\right).
$$

El producto resulta de escribir cada paso impar como \(3 z_i(1+1/(3z_i))/2\) y cada paso par como \(z_i/2\). Si \(z_i>K\) para todo \(0\le i<t\), entonces \(1\le P\le\exp(t/(3K))\). El original conserva el libro compuesto

$$
2^{A+t}u=3^{r+j}N+3^jB+2^A b_t
$$

y el reloj ordinario acumulado \(r+A+t+j\). Esta aplicación toma de F3 el registro afín del trayecto efectivo, con sus costes y aditivos. F3, composición sobre el original

Para \((\ell,t,u)\) fijo, todas esas trayectorias altas tienen el mismo \(j\). En efecto, dos segundos destinos de la banda \((2^{\ell-1},2^\ell]\) tienen razón a lo sumo 2, y los factores \(P\) añaden a la razón como máximo \(\exp(t/(3K))\). Dos valores distintos de \(j\) requerirían una razón al menos 3. Para \(X\) grande \(2\exp(t/(3K))<3\) uniformemente, puesto que \(t\le q_\ell\le8\lceil\log_2 X\rceil\). En particular, si ambas ramas tienen historial alto, la rama par tenía una entrada impar más antes del encuentro que la rama impar, que la añade en el último paso.

Con el valor único de \(j\), todos sus segundos destinos están en

$$
[\,c\exp(-t/(3K)),\,c\,],\qquad c=2^t u/3^j .
$$

Por la cota de intervalos, la masa de historiales altos de cualquiera de las dos preimágenes es a lo sumo

$$
\rho_X=C\left(\frac{\log X}{K}+\frac{X^{-67/80}}{Z_1(X)}\right).
$$

Este límite usa el peso original y vale incluso cuando la masa total de esa preimagen es pesada.

## Producto residual y llegada física a R21

Para cada triple del conjunto pesado original, sean \(e,o\) las dos masas completas y \(e_K,o_K\) sus restricciones a originales que visitaron \([1,K]\) antes de \(t\). No se vuelve a aplicar el umbral pesado después de hacer el recorte. Definimos

$$
P_{p,K}(X,Y)=
  \sum_{(\ell,t,u)\text{ pesado en }B_p}\frac{e_K o_K}{m_\ell}.
$$

El exceso \(eo-e_Ko_K\) es a lo sumo \((e-e_K)o+e(o-o_K)\le\rho_X(e+o)\). Para cada \((\ell,t)\), \(\sum_u(e+o)\le m_\ell\) por determinismo. Al sumar sobre \(O(\log X)\) bandas y \(O(\log X)\) tiempos se obtiene

$$
\sum_{(\ell,t,u)\text{ pesado en }B_p}\frac{eo-e_Ko_K}{m_\ell}
\le C\rho_X(\log X)^2
=O((\log X)^{-2p}).
$$

Por \(eo\le(e+o)\min(e,o)\le2eo\), concluimos

$$
\boxed{\displaystyle
P_{p,K}(X,Y)\le B_p(X,Y)
\le 2P_{p,K}(X,Y)+O((\log X)^{-2p}).
}
$$

Esta desigualdad actúa dentro del conjunto pesado y conserva su máscara original.

Para un original contado en \(e_K\) u \(o_K\), sea \(j_K<t\) su primera entrada desde \(z\) en \([1,K]\), y \(v=T^{j_K}(z)\). En \(X\) grande, \(z>K\). R20 certifica que esa primera entrada física es par y que \(K/2<v\le K\). Si \(v\in S_{\lceil\log_2 v\rceil}\) del catálogo R21 y \(j_K+8\lceil\log_2v\rceil\le8\ell\), el mismo original tiene sufijo certificado dentro del plazo, por concatenación. Eso contradice que \(\chi_{\ell,t}(u)=1\) lo lleve a la franja. Por tanto se pueden escribir \(e_K,o_K\) con la restricción adicional

$$
v\notin S_{\lceil\log_2 v\rceil}
\quad\text{o bien}\quad
j_K+8\lceil\log_2 v\rceil>8\ell .
$$

Se usa el catálogo Terras de R21 para el destino real par. Las primeras entradas certificadas que aún pueden contribuir ocurren a distancia \(O(\log\log X)\) del plazo, porque \(v\le K\). Falta demostrar \(P_{p,K}(X,Y)=O((\log X)^{-2p})\) con este recorte. Los dos cargos de timeout se conservan en la cota de la franja, con el normalizador \(Z_1(X)\). [R20, soporte de primera entrada](../../../../../lean/FirstLandingMass.lean#L176) · [R21, sufijo acotado y catálogo](../../../../../lean/OneOddOccupation.lean#L238)

## Contraste y nivel de evidencia

Se reutilizó el par físico de COALESCENCIA. En el paso 7 los estados \(83320\) y \(27773\) superan \(27000\), igual que sus estados precedentes. El primero lleva dos entradas impares y el segundo una. En el paso 8, la rama impar añade una y coinciden en \(41660\). Los segundos destinos \(1184995,1184981\) satisfacen los dos libros \(2^8\cdot41660=3^2\cdot1184995+5=3^2\cdot1184981+131\). La diferencia relativa \(14/1184981\) es menor que \(8/(3\cdot27773)\). El contraste confirma la compatibilidad de las dos ramas con el mismo número final de impares y la localización estrecha. Refuta eliminar una de ellas por esa restricción sola. Su alcance es el encuentro físico finito del recibo. [Par y costes originales](../../../FRANJA_SEIS/COALESCENCIA/RELEVO_COLLATZ.md#primer-falsador-exacto-de-la-contracción)

- **De Bono.** Se contrastó una exclusión por congruencia con la localización del antecedente mediante el aditivo relativo. La segunda acota una subclase real y separa la obligación de baja altura.
- **Papel, Lean e integración.** La cota de intervalo y la reducción a \(P_{p,K}\) se prueban en papel. El diagnóstico reutiliza un recorrido físico. Se usan las firmas existentes de R20/R21 y el libro de F3. La integración sumable sigue pendiente de \(P_{p,K}\) y de los timeouts declarados.
- Fuentes fijadas por SHA-256. COALESCENCIA TARDÍA 7decd003a24267d286f781894b878528b5539bb0b82c94a96ce6b01e88b46994. COALESCENCIA 8f6c5510dcc1f79de25a3ff395ee032e5731d96a2f92356a374fa0a33a030964. OCUPACIÓN LARGA 9f4142ce714b61579f7af84f39421a288e3f424a103d46698d71ca2fd7afcd2a. F3 ae2d61c2c86b37bdd545e6a63ec24948a3c32ac2da73c6e4c3e4a7ca465a7f6c.
