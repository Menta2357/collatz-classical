# RELEVO COLLATZ · BLOQUEADO

**Enunciado en papel.** Con reloj fijo \(k(X)=k(Y)\), para la ventana física de seis tiempos \(8\ell<t_{\mathrm T}(z)\le8\ell+6\), basta leer una ocupación viva a \(8\ell-1\) en un conjunto explícito de 16 estados. Con los pesos de la cohorte original, su masa satisface

$$
W_6^{\rm fijo}(X,Y)
\le \Theta_{\rm entrada}+\Theta_{\rm sufijo}
       +4\sqrt{\mathcal C_{\rm distintos}+O(X^{-\alpha})}.
$$

\(\mathcal C_{\rm distintos}\) es la masa de pares de originales distintos que coalescen en el mismo estado vivo a esa lectura, ponderada por banda y por el denominador completo. La cota es sumable bajo las hipótesis explícitas de abajo. La estimación de \(\mathcal C_{\rm distintos}\) queda abierta. [Franja de seis tiempos](../RELEVO_COLLATZ.md) · [R20, fibra y multiplicidad](../../../../lean/FirstLandingMass.lean#L185)

## Hipótesis y tiempo de lectura

En la parte común retenida de UMBRAL FIJO, el mismo original \(N\) tiene el mismo primer paso y, con \(k(X)=k(Y)\), el mismo segundo destino \(z=z_X=z_Y>2\). Usamos \(\ell=\lceil\log_2 z\rceil\) y \(\alpha=1001/1000\). Cada original pesa \(\omega_N=1/(NZ_1(X))\), con \(Z_1(X)=\sum_{N\in I_1(X)}1/N\), aunque se use una subfamilia de la cohorte. Se conservan el reloj Terras \(A(N)\) hasta \(z\), el reloj ordinario \(s+k(X)+A(N)\) y el aditivo \(B(N)\) de \(2^{A(N)}z=3^{s+k(X)}N+B(N)\).

En este dominio el plazo acumulado común es \(L=A(N)+8\ell\). La masa de cambio entre plazos es cero. La cantidad estudiada aquí es la masa de la ventana física \(L<t_{\mathrm T}(N)\le L+6\), que es la misma ventana relativa a \(z\) del relevo anterior. Las entradas a 1 de esta ventana son reales y pertenecen a los originales de la cohorte, con su restricción a \(G^c\) si se impone esa etiqueta. Basta trabajar siempre sobre esa misma restricción. [UMBRAL FIJO, peso y plazo](../../UMBRAL_FIJO/RELEVO_COLLATZ.md#dominio-peso-y-plazo-acumulado) · [FRANJA SEIS, reloj del mismo original](../RELEVO_COLLATZ.md#estrato-y-reloj-del-mismo-original)

Sea \(q_\ell=8\ell-1\) el tiempo de lectura desde \(z\), en Terras. Por R20, la primera entrada en \([1,2]\) desde un estado mayor que 2 es \(4\to2\). R21 acredita un paso desde 2 hasta 1. Para que el original esté en la franja, el estado en \(q_\ell\) debe estar vivo por encima de 2 y llegar a 4 en a lo sumo cinco pasos, permaneciendo por encima de 2 hasta llegar a 4.

La tabla se deduce aplicando cinco veces las dos fórmulas inversas reales de R20 a \(4\), \(E(u)=2u\) y \(O(u)=(2u-1)/3\) cuando \(u\equiv2\pmod3\), con estados mayores que 2.

| Pasos Terras hasta \(4\) | Estados posibles vivos |
|---:|---|
| 0 | \(4\) |
| 1 | \(8\) |
| 2 | \(5,16\) |
| 3 | \(3,10,32\) |
| 4 | \(6,20,21,64\) |
| 5 | \(12,13,40,42,128\) |

Sea \(D\) la unión de las filas. Son disjuntas, pues una segunda visita a 4 después de la primera ya habría pasado por 2. Cada estado de la fila \(d\) lleva un sufijo efectivo de \(d+2\) pasos Terras hasta 1, por \(4\to2\to1\). Sobre una trayectoria viva en \(q_\ell\),

$$
T^{q_\ell}(z)\in D
\quad\Longleftrightarrow\quad
8\ell<t_{\mathrm T}(z)\le8\ell+6 .
$$

Los seis términos se agrupan así en un solo tiempo por banda. El sufijo real preserva el original. Si un tramo de \(j\) pasos Terras con \(o\) entradas impares y aditivo \(b\) se añade a un libro \((A,O,B)\), el total es \((A+j,O+o,3^oB+2^Ab)\) y su reloj ordinario es \(A+j+O+o\). [R20, preimágenes y fibras](../../../../lean/FirstLandingMass.lean#L81) · [R21, sufijo acotado](../../../../lean/OneOddOccupation.lean#L238)

## Timeouts y desigualdad agregada

Fijamos cualquier horizonte ordinario de entrada \(H_{\rm in}\) y horizontes Terras \(H_\ell\) para la continuación, medidos desde el segundo destino. Sea \(\Theta_{\rm entrada}\) el peso, con \(Z_1(X)\), de los originales de la cohorte que aún podrían pertenecer a la familia objetivo y cuyo prefijo común requerido queda sin resolver al corte de entrada. Para los prefijos resueltos con \(H_\ell<q_\ell\), sea \(\Theta_{\rm sufijo}\) el peso de los originales que todavía siguen por encima de 2 hasta \(H_\ell\), incluido un no paso. Los que ya entraron en 2 a ese corte quedan fuera de la franja. Estos dos cargos usan familias disjuntas y cubren toda falta de lectura para el evento estudiado.

En cada banda evaluable, \(H_\ell\ge q_\ell\), sea \(m_\ell\) la masa de originales asignados a esa banda antes de filtrar la supervivencia. Definimos la ocupación viva por estado

$$
\lambda_\ell(u)=\sum_{\substack{N\text{ asignado a }\ell,\ u=T^{q_\ell}(z(N))\\
                              \tau_2(z(N))>q_\ell}}\omega_N .
$$

Entonces \(W_6^{\rm fijo}\le\Theta_{\rm entrada}+\Theta_{\rm sufijo}+\sum_\ell\sum_{u\in D}\lambda_\ell(u)\). Un original que sigue vivo en \(q_\ell\) se clasifica por el sufijo de la tabla y su estado en esa lectura. El horizonte \(H_\ell=q_\ell\) basta para decidir la ventana mediante ese sufijo. En particular, el presupuesto no requiere esperar a que se resuelvan los originales que no llegan por el sufijo certificado.

Para cada banda con \(m_\ell>0\), tomamos los pares ordenados de originales distintos y ponemos

$$
\mathcal C_{\rm distintos}=
\sum_{\ell}
\sum_{\substack{N\ne M\text{ asignados a }\ell\\
              \tau_2(z(N)),\tau_2(z(M))>q_\ell\\
              T^{q_\ell}(z(N))=T^{q_\ell}(z(M))}}
\frac{\omega_N\omega_M}{m_\ell}.
$$

Las bandas vacías aportan cero. El cuadrado de la ocupación, sumado por estado y dividido por \(m_\ell\), se descompone en \(\mathcal C_{\rm distintos}\) y la diagonal \(\sum_\ell m_\ell^{-1}\sum_{N\text{ vivo en }\ell}\omega_N^2\). Esta última es a lo sumo \(\#\{\ell\}/(Z_1(X)X^\alpha)=O(X^{-\alpha})\), porque \(N\ge X^\alpha\), hay \(O(\log X)\) bandas de segundos destinos y \(Z_1(X)\asymp\log X\).

Por Cauchy–Schwarz en estado y luego en banda, y usando \(\sum_\ell m_\ell\le1\),

$$
\sum_\ell\sum_{u\in D}\lambda_\ell(u)
\le \sqrt{|D|\sum_\ell m_\ell}\,
     \sqrt{\sum_\ell\frac{1}{m_\ell}\sum_u\lambda_\ell(u)^2}
\le 4\sqrt{\mathcal C_{\rm distintos}+O(X^{-\alpha})}.
$$

El factor depende de los 16 estados y no del número de palabras ni del número de bandas. La división por \(m_\ell\) en los pares usa la masa inicial asignada a la banda y cada \(\omega_N\) sigue usando \(Z_1(X)\). [OCUPACIÓN LARGA, conservación de originales](../../OCUPACION_LARGA/RELEVO_COLLATZ.md#residuo-y-peso-del-tramo-siguiente)

## Primera falsación exacta

La dominación armónica puntual \(\lambda_t(u)\le K/u\) con \(K\) fijo no se propaga por la dinámica viva. El contraste usa un sufijo certificado ya disponible. Desde \(437\), un paso Syracuse da \(41\) con cinco pasos Terras, porque \(3\cdot437+1=2^5\cdot41\). El recibo DEFECTO da 69 pasos Terras desde 41 a la primera visita a 1 y su última valuación 4 fija la última entrada impar en 5. Por tanto, desde \(437\) se llega a 1 en 74 pasos, en la franja de \(\ell=9\), y el tramo final es \(5\to8\to4\to2\to1\), con 5 leído en 70 y 8 en 71.

Dos originales distintos presentan el mismo estado inicial del sufijo. Tomamos \(N=1165,4661\), que pasan a \(437\) por un paso Syracuse con valuación 3 y 5, respectivamente. Sus prefijos tienen aditivo 1, relojes Terras 3 y 5 y ordinarios 4 y 6. En esta cohorte de contraste \(Z=1/1165+1/4661\). Al tiempo 70 relativo al sufijo, toda la masa está en 5 y cumple el perfil \(K/u\) con \(K=5\). Al tiempo 71 sigue viva en 8, con masa \(1>5/8\). Ambos originales aparecen en la suma aunque el destino sea único. La parte de pares distintos es exactamente \(2\cdot1165\cdot4661/(1165+4661)^2>0\). La falsación es local al operador de sufijo. La estimación asintótica para las cohortes de Tao sigue abierta. [DEFECTO, certificado reutilizado de 41 a 1](../../DEFECTO/RELEVO_COLLATZ.md#falsador-de-la-referencia-global)

## Próximo paso exacto

Para toda sucesión \(X_i\to\infty\), \(X_{i+1}=X_i^\alpha\), y umbrales \(Y_i\) en el mismo tramo de \(k\), basta un \(p>0\) con

$$
\Theta_{{\rm entrada},i}+\Theta_{{\rm sufijo},i}
      =O((\log X_i)^{-p}),
\qquad
\mathcal C_{{\rm distintos},i}=O((\log X_i)^{-2p}).
$$

Entonces \(\sum_i W_6^{\rm fijo}(X_i,Y_i)<\infty\), por crecimiento geométrico de \(\log X_i\). Basta la misma cota de pares si se demuestra sólo para estados \(u\in D\). El siguiente productor debe acotar esos pares de originales vivos a \(q_\ell\), o directamente la suma de ocupaciones en \(D\), pagando los timeouts declarados. La lectura puntual y la cota diagonal ya quedan justificadas. [FRANJA SEIS, cantidad agregada abierta](../RELEVO_COLLATZ.md#cantidad-exacta-que-queda-por-producir)

## Evidencia y alcance

- Cálculo en papel con las firmas ya existentes de R20 y R21. La tabla usa sólo las cinco capas inversas requeridas y el sufijo \(4\to2\to1\).
- Se contrastó una única hipótesis de dominación local mediante los dos originales de una misma cohorte y el certificado existente desde 41. No se recompilaron padres.
- Fuentes locales fijadas por SHA-256. FRANJA SEIS 350ad7622dbd141ec3c26a7fce5f984ee96bac99cbf2163fbce66bb592cb18d3. UMBRAL FIJO b1a14f086a849cec0e46b4790c1a2ce4740c36eaaf0cef7913a2697ee94e83d2. DEFECTO bbf96e0f8262360a7848ae13e410091defb99ce3026997725446363df77a61d8.
