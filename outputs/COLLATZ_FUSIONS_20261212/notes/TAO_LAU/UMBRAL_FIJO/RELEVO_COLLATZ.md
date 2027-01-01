# RELEVO COLLATZ · Defecto a umbral fijo

**Delta en papel.** Si \(X/2<Y\le X\) y \(k(Y)=k(X)\), donde \(k(U)=\lfloor\log_2 U/16\rfloor\), el residual de R21 satisface, uniformemente en un par de palabras fijado y también para todas las celdas juntas,

$$
\left|\mathcal R^c(X)-\frac{Z_1(Y)}{Z_1(X)}\mathcal R^c(Y)\right|
    \le C\log(X/Y)+O(X^{-\eta}).
$$

Al cambiar \(k\), se añade exactamente, sobre los originales comunes con el mismo primer paso, un término por los tiempos de primera llegada a 1 que quedan entre los dos plazos acumulados. La desigualdad transfiere un defecto \(o(1)\) desde un umbral con \(\log(X/Y)=o(1)\) y el mismo reloj de segundo paso. [Presupuesto anterior](../CERTIFICADOS_EN_PROGRESION/RELEVO_COLLATZ.md#presupuesto-que-queda-abierto) · [OCUPACIÓN LARGA](../OCUPACION_LARGA/RELEVO_COLLATZ.md)

**Primer bloqueo.** Falta un umbral de comparación que ya tenga defecto \(o(1)\), o una cota directa del residual a \(X\). Si los relojes de segundo paso difieren, también hay que acotar la masa de los originales comunes que vencen en el intervalo entre plazos. La cota es absoluta en la medida de originales del anillo completo.

## Dominio, peso y plazo acumulado

Usamos \(I_1(U)=[U^\alpha,U^{\alpha^2}]\cap(2\mathbb N+1)\), \(\alpha=1001/1000\) y \(Z_1(U)=\sum_{N\in I_1(U)}1/N\). Para \(A\) conjunto de originales escribimos \(\mu_U(A)=Z_1(U)^{-1}\sum_{N\in A\cap I_1(U)}1/N\). \(\mathcal A_U^c\) contiene los originales de \(G^c\) en las celdas largas retenidas de OCUPACIÓN LARGA, con primer destino \(y_U\in(U/2,U]\) y segundo destino real \(z_U=\operatorname{Syr}^{T_U+k(U)}(N)\). Se conservan las condiciones originales sobre las palabras y el horizonte ordinario de primer paso.

Para ese mismo \(N\), sea \(A_U(N)\) el reloj Terras acumulado hasta \(z_U\) y \(B_U(N)\) el aditivo entero. Si \(s=T_U(N)\), quedan las identidades \(2^{A_U}z_U=3^{s+k(U)}N+B_U\) y \(t_{\rm ord}=s+k(U)+A_U\) para el prefijo físico. Definimos el plazo acumulado de R21 por

$$
L_U(N)=A_U(N)+8\lceil\log_2 z_U(N)\rceil .
$$

Como el segundo destino retenido es mayor que 1 para \(U\) grande y Syracuse fija 1, todo el prefijo precede a la primera visita a 1. Por tanto, si \(t_{\mathrm T}\) denota el primer tiempo Terras de llegada a 1,

$$
\mathcal R^c(U)=\frac{1}{Z_1(U)}
   \sum_{\substack{N\in\mathcal A_U^c\\ t_{\mathrm T}(N)>L_U(N)}}\frac1N .
$$

Esta identidad también vale para un par de palabras concreto. La comparación se hace entre originales idénticos y mantiene por separado las preimágenes que coalescen. [OCUPACIÓN LARGA, reconstrucción y relojes](../OCUPACION_LARGA/RELEVO_COLLATZ.md#residuo-y-peso-del-tramo-siguiente) · [R21, firma del catálogo](../../../lean/OneOddOccupation.lean#L256)

## Cota nueva para las franjas de cambio

Para cualquier intervalo real \(J\subseteq[X/4,X]\) de longitud \(\delta\), se tiene

$$
\mu_X(T_X<\infty,\ P_X\in J)\le C\frac{\delta}{X}+O(X^{-\eta}).
$$

En efecto, la excepción al conjunto \(T_X\le k(X),\,A_{T_X}\le3k(X)\) cuesta \(O(X^{-\eta})\) por el horizonte previo. En cada palabra admisible de longitud \(s\) y suma de valuaciones \(A\), los destinos reales están en una clase módulo \(2\cdot3^s\). Hay a lo sumo \(\delta/(2\cdot3^s)+1\) de ellos en \(J\), aun antes de aplicar el recorte de supervivencia. Su peso por original es \(3^s2^{-A}/[Z_1(X)(y-f_w)]\), con \(0\le f_w\le3^s\le X^{1/10}\). Para \(X\) grande, \(y-f_w\ge X/8\). Al sumar se usa \(\sum_{|w|=s}2^{-A}=1\), \(k(X)=O(\log X)\) y \(Z_1(X)\asymp\log X\). El término del extremo de cada progresión suma \(O(3^{k(X)}/(XZ_1(X)))\). La estimación suma los pesos de las preimágenes. [BANDA, clase de aterrizaje y reconstrucción](../BANDA/RELEVO_COLLATZ.md#desintegración-exacta-por-prefijos) · [Horizonte en el anillo completo](../RELEVO_COLLATZ.md#prueba-del-adaptador)

\(I_1(X)\) y \(I_1(Y)\) difieren en dos franjas de originales de masa total \(O((\log(X/Y)+X^{-c})/\log X)\), bajo el denominador \(Z_1(X)\), por la suma armónica en sus extremos. Sobre los originales comunes que contribuyen a alguna de las bandas y para los que \(P_X\) es real, si \(P_X\le Y\), también \(P_Y=P_X\) con el mismo primer tiempo. Pertenecer a ambas bandas equivale entonces a \(P_X\in(X/2,Y]\). El desacuerdo de bandas o de primer paso se carga a las franjas de destino \((Y/2,X/2]\) y \((Y,X]\). La cota anterior las acota por \(O(\log(X/Y))+O(X^{-\eta})\). Los recortes de celdas y palabras eliminan una masa excepcional de orden \(O(X^{-\eta})\) en los anillos completos, uniformemente para \(X/2<Y\le X\). Restringirse a \(G^c\), un predicado del original, no añade un error de cambio. [BANDA, recorte de intervalos](../BANDA/RELEVO_COLLATZ.md#presupuesto-sobre-progresiones-largas) · [OCUPACIÓN LARGA, recortes de palabras](../OCUPACION_LARGA/RELEVO_COLLATZ.md#palabras-de-primer-aterrizaje-retenidas)

Sea \(\mathcal C^c_{X,Y}\) la intersección de las dos familias retenidas donde el primer tiempo y destino coinciden. En esa intersección, antes de renormalizar, las dos sumas llevan literalmente el peso \(1/(NZ_1(X))\). Definimos

$$
W^c_{X\leftarrow Y}=
 \frac{1}{Z_1(X)}
 \sum_{\substack{N\in\mathcal C^c_{X,Y}\\
    L_X(N)<t_{\mathrm T}(N)\le L_Y(N)}}\frac1N .
$$

El término cuenta los originales comunes que exceden el plazo a \(X\) pero lo cumplen a \(Y\). Se deduce

$$
\boxed{\displaystyle
\mathcal R^c(X)
 \le \frac{Z_1(Y)}{Z_1(X)}\mathcal R^c(Y)
      + C\log(X/Y)+O(X^{-\eta})+W^c_{X\leftarrow Y}.
}
$$

La comparación inversa usa el intervalo de plazos al revés. Si \(k(X)=k(Y)\), el segundo destino y todo su prefijo coinciden en \(\mathcal C^c_{X,Y}\), así que los dos plazos acumulados son iguales. Esta parte de la comparación vale también por celda con el mismo par de palabras, pues el par viene fijado por el primer paso y los siguientes \(k(X)\) pasos reales. La cota global se obtiene contando cada original una vez.

Si \(k(X)=k(Y)+1\), en la parte común el segundo destino a \(X\) es un paso Syracuse después del segundo destino a \(Y\). Para esa valuación \(a\), se cumple

$$
L_X-L_Y
 =a+8\big(\lceil\log_2 z_X\rceil-\lceil\log_2 z_Y\rceil\big)
 \in\{8-7a,\ 16-7a\}.
$$

En efecto, \(2^az_X=3z_Y+1\) y \(3z_Y+1\) sube uno o dos niveles de techo binario respecto a \(z_Y\). Esta diferencia entera puede subsistir aunque el cambio relativo de umbral tienda a cero. La suma \(W^c_{X\leftarrow Y}\) identifica el dato de llegada que se necesita para ese traslado.

## Celda concreta del complemento

Fijamos de antemano \(X_0=2^{128}\), \(w=(2)\) y \(v=(2)^8\). La celda es

$$
\{z\in F_v(J_{w,1}(X_0)):\ z\equiv1\bmod(2\cdot3^9),\
      N(z)=(4^9z-(4^9-3^9))/3^9\in G^c\}.
$$

El intervalo de originales \([9X_0/8,73X_0/64]\) cabe en el primer anillo y se proyecta en la banda en un intervalo de longitud \(3X_0/256>X_0^{3/4}\). Se comprueba el anillo por \(u/(1+u)\le\log(1+u)\le u\) y \(2/3<\log 2<7/10\). Tomamos \(N=1+2\cdot4^9q\) con el menor \(q\) tal que \(N\ge9X_0/8\) y \(3^9q\equiv-1\bmod2^{90}\). Así se obtiene un original concreto de ese intervalo con las nueve valuaciones iniciales iguales a 2. La última congruencia elige un prefijo creciente de 90 pasos Syracuse después del segundo destino y forma parte de la selección del test.

La comprobación entera dio

$$
\begin{aligned}
N&=382818072362335301073517728242711658497,\\
y&=287113554271751475805138296182033743873,\\
z_{X_0}&=28743774865371115612144658832554983423.
\end{aligned}
$$

El prefijo hasta \(z_{X_0}\) tiene 9 pasos Syracuse, 18 Terras, 27 ordinarios y aditivo \(4^9-3^9\). El sufijo dio 906 pasos Terras con 493 entradas impares, con primera llegada ordinaria desde \(N\) en 1426 pasos. En particular \(N\in G^c\), por \(10.46\log N<10.46(129)(7/10)<1426\). El aditivo entero del sufijo es \(2^{906}-3^{493}z_{X_0}\), y el total se obtiene como \(3^{493}(4^9-3^9)+2^{18}(2^{906}-3^{493}z_{X_0})\).

En el contraste \(Y_0=X_0-1\) el mismo \(N\) sigue en el primer anillo y en la banda de primer aterrizaje. El segundo tramo tiene siete pasos Syracuse en lugar de ocho y \(\ell(z_{Y_0})=\ell(z_{X_0})=125\). Los plazos desde \(N\) son 1016 y 1018 pasos Terras, respectivamente. La primera llegada Terras desde \(N\) es 924, por lo que este original cumple ambos. El test comprueba el cambio de plazo, con el mismo original y peso, sin aportar una estimación de la frecuencia de tiempos entre plazos. Su contribución al peso de su celda a \(X_0\) es \(1/(NZ_1(X_0))\).

## Hipótesis exacta para continuar

Para los umbrales prescritos \(X_i\), basta disponer de \(Y_i\le X_i\) con \(\log(X_i/Y_i)=o(1)\), \(\mathcal R^c(Y_i)=o(1)\) y \(W^c_{X_i\leftarrow Y_i}=o(1)\). En una misma ventana de \(k\), la última hipótesis es automática. Para obtener el defecto directamente en \(X_i\) sigue abierta la estimación de la suma original \(1/(NZ_1(X_i))\) en la celda retenida de \(G^c\) por encima del plazo \(L_{X_i}(N)\), agregada sobre las celdas. La aproximación de normalizadores y el control uniforme de las franjas ya están pagados. [Presupuesto anterior](../CERTIFICADOS_EN_PROGRESION/RELEVO_COLLATZ.md#presupuesto-que-queda-abierto)

## Recibo

- **De Bono, blanco y negro.** Objetivo fijo en umbrales prescritos, mismo original, plazo acumulado y masa armónica. Se contrastó mover el umbral manteniendo \(k\) y cruzar el salto de \(k\) con el mismo prefijo de entrada.
- **Rojo, verde y amarillo.** La comparación mediante franjas separa el coste geométrico del cambio de la estimación de tiempos que queda pendiente. El contraste puntual muestra un cambio entero de plazo en una celda concreta de \(G^c\).
- **Azul.** Desigualdad en papel y comprobación entera puntual, con la firma de R21 ya existente. La hipótesis de transferencia por plazos sigue abierta. Se conservan NO_DENSITY_THEOREM, NO_RHO_CERTIFICATE, NO_ALMOST_ALL y NO_GLOBAL_COLLATZ_CLAIM para el objetivo de F5.
- Fuentes locales fijadas por SHA-256. CERTIFICADOS EN PROGRESIÓN 4beb3221cf88208cbd9444fca3765a03cef92d5664ec66567a2f4afa731f2324. BANDA e944075a28f8204f502f667bc93360380ae32e9f2e4128d86d468a706c317d44. OCUPACIÓN LARGA 9f4142ce714b61579f7af84f39421a288e3f424a103d46698d71ca2fd7afcd2a.
