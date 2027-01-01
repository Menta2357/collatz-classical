# RELEVO COLLATZ · BLOQUEADO

**Delta en papel.** Con \(k(X)=k(Y)\), en la parte evaluable de la franja separamos las parejas de originales distintos según su primer encuentro desde el segundo destino. Las que ya coinciden ahí aportan \(O(X^{-67/80})\). Las que se unen durante los primeros \(J=\lfloor(7/6)\log_2 X\rfloor\) pasos Terras aportan \(O(X^{-1/48})\). Ambas cotas son uniformes y sus raíces son sumables en la cadena de Tao. Queda una suma exacta de productos entre las dos preimágenes vivas de estados que llegan a \(D\) en el tiempo restante. [Agregación de la franja](../AGREGACION/RELEVO_COLLATZ.md) · [R20, recurrencia de fibras físicas](../../../../lean/FirstLandingMass.lean#L149)

## Hipótesis y descomposición exacta

Conservamos la cohorte original \(I_1(X)\), sus restricciones comunes de entrada y sus bandas \(\ell=\lceil\log_2 z(N)\rceil\) evaluables a \(q_\ell=8\ell-1\). El peso por original es \(\omega_N=1/(NZ_1(X))\) y \(m_\ell\) es la masa de los originales asignados a la banda antes del filtro de supervivencia. Los dos cargos de timeout de AGREGACIÓN se aplican al final en ese mismo denominador. En la parte evaluable ponemos

$$
\lambda_{\ell,t}(u)=
  \sum_{\substack{N\text{ asignado a }\ell,\ T^t(z(N))=u\\
                  \tau_2(z(N))>t}}\omega_N .
$$

\(T\) es Terras y \(\tau_2\) es la primera entrada en \([1,2]\) medida desde \(z(N)\). Sea \(\chi_{\ell,t}(u)\) el indicador de que el recorrido desde \(u\) sigue estrictamente por encima de 2 hasta \(q_\ell-t\) y termina en \(D\) en ese tiempo. Toda pareja \(N\ne M\) que contribuye al término restringido a \(D\) tiene un primer tiempo común \(0\le t\le q_\ell\). Una vez unida, sigue el mismo recorrido Terras, aunque sus originales y sus libros anteriores sean distintos.

La parte ya coincidente en el segundo destino es exactamente

$$
C_0=
\sum_{\ell:m_\ell>0}\frac1{m_\ell}
\sum_z \chi_{\ell,0}(z)
\left[
\lambda_{\ell,0}(z)^2-\sum_{\substack{N\text{ asignado a }\ell\\ z(N)=z}}\omega_N^2
\right].
$$

Para \(t\ge1\), el primer encuentro en \(u\) exige estados distintos a \(t-1\). Las dos preimágenes vivas de R20 son \(2u\) y \(b(u)=(2u-1)/3>2\), con la segunda disponible cuando \(u\equiv2\pmod3\). A la inversa, dos originales en estos estados distintos a \(t-1\) se unen por primera vez a \(t\), por determinismo. Por tanto

$$
\boxed{\displaystyle
C_{\rm distintos}^{D}=C_0+
 2\sum_{\ell:m_\ell>0}\frac1{m_\ell}
  \sum_{t=1}^{q_\ell}
  \sum_{\substack{u>2,\ u\equiv2\pmod3\\ b(u)>2}}
    \chi_{\ell,t}(u)\,
    \lambda_{\ell,t-1}(2u)\lambda_{\ell,t-1}(b(u)).
}
$$

El factor dos cuenta ambos órdenes de la pareja. Se usa el producto de masas de las dos preimágenes físicas y cada pareja aparece una sola vez. Los relojes del prefijo original siguen separados. Si un original lleva \((A,O,B)\) en el registro Terras, con \(O\) entradas impares, y añade \(j\) pasos Terras con \(o\) impares y aditivo \(b\), su libro pasa a \((A+j,O+o,3^oB+2^Ab)\) y el tiempo ordinario total es \(A+j+O+o\). [Agregación, registro y timeouts](../AGREGACION/RELEVO_COLLATZ.md#timeouts-y-desigualdad-agregada)

## Cotas para coincidencias iniciales y encuentros tempranos

Sea \(h=\lfloor(\log_2 X)/64\rfloor\) y \(k=\lfloor(\log_2 X)/16\rfloor\), como en OCUPACIÓN LARGA. Para una palabra \(w\) de longitud \(s\le h\) hasta el primer paso y una palabra \(v\) de longitud \(k\) hasta \(z\), sean \(A=A_w+A_v\) y \(B=3^kB_w+2^{A_w}B_v\). La identidad de la palabra da, para un destino \(z\), a lo sumo un original y el peso exacto

$$
\frac{3^{s+k}2^{-A}}{Z_1(X)(z-2^{-A}B)}.
$$

En las palabras retenidas, \(A_v\le2.1k\), \(y>X/2\) y \(3>2^{3/2}\). La parte lineal del tramo \(v\) da \(z\ge (X/2)2^{-0.6k}\ge \tfrac12X^{77/80}\). El aditivo normalizado cumple \(0\le2^{-A}B\le3^{s+k}\le X^{1/8}\), pues \(s+k\le (5/64)\log_2 X\) y \(3<2^{8/5}\). Al sumar sobre todas las palabras posibles de longitud fija, \(\sum_w2^{-A_w}\le1\) y \(\sum_v2^{-A_v}\le1\). El recorte de las palabras o de los originales sólo reduce la suma. Al sumar \(3^{s+k}\) sobre \(s\le h\) se obtiene

$$
\sup_{\ell,z}\lambda_{\ell,0}(z)
\le \frac{C X^{-67/80}}{Z_1(X)}.
$$

Con \(\sum_z\lambda_{\ell,0}(z)=m_\ell\), y \(O(\log X)\) bandas, esto da \(C_0\le C X^{-67/80}\). [OCUPACIÓN LARGA, pesos, longitudes y rango](../../OCUPACION_LARGA/RELEVO_COLLATZ.md#palabras-de-primer-aterrizaje-retenidas)

Cada segundo destino es imagen de al menos un paso Syracuse, luego es coprimo con 3. Terras conserva esa propiedad. En el árbol inverso restringido a esos estados, un destino \(1\bmod3\) admite sólo el predecesor par de tipo \(2\bmod3\). Un destino \(2\bmod3\) admite el par de tipo \(1\bmod3\) y a lo sumo un impar de cualquiera de esos tipos. Por inducción, con \(F_1=F_2=1\), el número de preimágenes coprimas con 3 a profundidad \(t\) está acotado por \(F_{t+1}\) para el tipo 1 y \(F_{t+2}\) para el tipo 2. El filtro vivo sólo elimina preimágenes. Por ello

$$
\sup_u\lambda_{\ell,t}(u)\le
  \frac{C X^{-67/80}}{Z_1(X)}\,\varphi^t,
\qquad \varphi=(1+\sqrt5)/2.
$$

Se tiene \(\varphi^{10}=55\varphi+34<128\), usando \(\varphi<5/3\). Para \(J=\lfloor(7/6)\log_2 X\rfloor\), \(\varphi^J\le X^{49/60}\), y \(67/80-49/60=1/48\). Como \(q_\ell\ge J\) para \(X\) grande, cada pareja con primer encuentro entre 1 y \(J\) que llega viva a \(D\) también coincide y está viva en \(J\). La suma de sus pesos es a lo sumo

$$
\sum_{\ell:m_\ell>0}\frac{\sum_u\lambda_{\ell,J}(u)^2}{m_\ell}
\le \sum_\ell\sup_u\lambda_{\ell,J}(u)
=O(X^{-1/48}),
$$

donde \(\sum_u\lambda_{\ell,J}(u)\le m_\ell\). La cota es acumulada y evita una suma adicional por tiempos.

## Primer falsador exacto de la contracción

Tomamos \(z_1=1184995\) y \(z_2=1184981\), en la misma banda \(\ell=21\), impares y coprimos con 3. Las palabras de valuaciones \((1,9)\) y \((7,3)\) llevan a \(10415\) en 10 pasos Terras. Sus aditivos enteros son 5 y 131, respectivamente, como se comprueba por \(9z_1+5=2^{10}\cdot10415=9z_2+131\). En \(t=7\) los estados vivos son \(83320\) y \(27773\), las dos preimágenes de \(41660\). La primera igualdad ocurre a \(t=8\). El sufijo común verificado desde \(10415\) alcanza 1 por primera vez en 161 pasos Terras y lee \(5\in D\) en el tiempo 167 medido desde los dos \(z\). Por eso las dos trayectorias están en la propia franja de seis tiempos, con llegada a 1 en 171.

Los originales de contraste \(1579993\) y \(3159949\) llegan a \(z_1,z_2\) en un paso Syracuse de valuación 2 y 3 respectivamente, ambos con aditivo 1. Sus relojes Terras acumulados al encuentro son 10 y 11, y sus relojes ordinarios son 13 y 14. Los aditivos acumulados son \(3^2+2^2\cdot5=29\) y \(3^2+2^3\cdot131=1057\). Con el único denominador \(Z=1/1579993+1/3159949\), la masa de pares distintos coincidentes pasa de cero a \(2\omega_1\omega_2>0\) en ese paso. Esto refuta la contracción local sin término de creación, incluso al conservar sólo trayectorias que llegan a \(D\) a la lectura. El contraste usa una cohorte física finita para el operador R20. La estimación asintótica en los anillos completos sigue abierta.

## Primera obligación pendiente

Sea \(C_{>J}^{D}\) la suma de productos del recuadro restringida a \(J<t\le q_\ell\). La descomposición probada da

$$
C_{\rm distintos}^{D}=C_{>J}^{D}+O(X^{-1/48}),\qquad
W_6^{\rm fijo}\le
\Theta_{\rm entrada}+\Theta_{\rm sufijo}
+4\sqrt{C_{>J}^{D}+O(X^{-1/48})}.
$$

El siguiente productor debe acotar el producto de las dos ocupaciones vivas anteriores a un encuentro tardío, sólo para \(u\ge8\), \(u\bmod9\in\{2,8\}\) y \(\chi_{\ell,t}(u)=1\). El residuo \(5\bmod9\) daría una preimagen impar divisible por 3 y, por tanto, vacía en estas fibras. En el instante final \(t=q_\ell\) sólo pueden contribuir \(u=8,20,128\) de \(D\). En la cadena \(X_{i+1}=X_i^\alpha\), basta \(C_{>J}^{D}=O((\log X)^{-2p})\) y que ambos timeouts sumen \(O((\log X)^{-p})\), para un \(p>0\) fijo. La multiplicidad física y el peso armónico han pagado la coincidencia inicial, los encuentros tempranos y la diagonal. El término tardío exige el control conjunto de las dos ramas vivas.

## Evidencia y alcance

- **De Bono.** Se fijó la llegada a \(D\) y se compararon una contracción paso a paso y el registro de la primera unión. El contraste refuta la primera como regla local y la segunda produce una descomposición disjunta con una cota temprana.
- **Papel y comprobación exacta.** Se reutiliza la firma de R20 para la unión física de las dos fibras y el certificado ya fijado de \(D\). Se verificó una sola pareja de recorridos, sus primeros tiempos y sus aditivos. El estado abierto es \(C_{>J}^{D}\).
- Fuentes locales fijadas por SHA-256. AGREGACIÓN ef120c495bf93f92f5521cbc5e65f43157257a392db9d25d2a92eb9d4f16963a. OCUPACIÓN LARGA 9f4142ce714b61579f7af84f39421a288e3f424a103d46698d71ca2fd7afcd2a.
