# RELEVO COLLATZ · Franja de seis pasos de R21

**Lema en papel.** En el estrato \(a=2\), con \(\lceil\log_2 z_Y\rceil=\lceil\log_2 z_X\rceil+1\), la masa de \(L_Y-6<t_{\mathrm T}(N)\le L_Y\) es exactamente la masa de primeras entradas Terras en \(2\) desde \(z_X\) a los tiempos \(8\lceil\log_2 z_X\rceil,\ldots,8\lceil\log_2 z_X\rceil+5\). Cada entrada viene del mismo estado previo \(4\) y añade el sufijo real \(2\to1\). La desintegración conserva \(1/(NZ_1(X))\) y da \(O(X^{-19/160}/\log X)\) uniformemente por palabra retenida, incluso al sumar sus bandas. [UMBRAL FIJO](../UMBRAL_FIJO/RELEVO_COLLATZ.md) · [R20, fibra de primer aterrizaje](../../../lean/FirstLandingMass.lean#L185) · [R21, certificado del destino \(2\)](../../../lean/OneOddOccupation.lean#L273)

**Primer bloqueo agregado.** Falta demostrar que la ocupación ponderada de \(4\), entre las trayectorias que siguen por encima de \(2\) y en los seis tiempos indicados, es \(o(1)\) al reunir las palabras. Las cotas de destino controlan el peso de las progresiones que entran al problema. El dato pendiente es qué fracción de ellas sigue el recorrido requerido hasta un tiempo exacto.

## Estrato y reloj del mismo original

Tomamos \(X/2<Y<X\) con \(k(X)=k(Y)+1\), \(k(U)=\lfloor\log_2U/16\rfloor\), y originales comunes con el mismo primer paso Syracuse y el mismo primer destino. Conservamos ambos recortes de OCUPACIÓN LARGA y el denominador \(Z_1(X)=\sum_{N\in I_1(X)}1/N\). Escribimos \(\ell=\lceil\log_2 z_X\rceil\). En el estrato pedido se cumple

$$
4z_X=3z_Y+1,\quad \lceil\log_2 z_Y\rceil=\ell+1,\quad
A_X=A_Y+2,\quad B_X=3B_Y+2^{A_Y}.
$$

\(A_U,B_U\) son el reloj Terras y el aditivo entero desde el original. El paso adicional cuesta un Syracuse y tres ordinarios. Así \(L_X=A_X+8\ell=L_Y-6\). Como \(z_X>2\) para \(X\) grande en las ramas retenidas y 1 es fijo en Syracuse, el prefijo contado precede a la primera visita a 1. Por tanto

$$
L_Y-6<t_{\mathrm T}(N)\le L_Y
\quad\Longleftrightarrow\quad
8\ell<t_{\mathrm T}(z_X)\le8\ell+6.
$$

Para \(z_X>2\), sea \(\tau_2(z_X)\) la primera entrada Terras en \([1,2]\). Un cruce real desde un estado mayor que 2 solamente puede ser \(4\to2\). En efecto, el paso impar desde \(n\ge3\) sube por encima de 2 y un paso par desde \(n>2\) puede caer ahí solamente si \(n=4\). Entonces \(t_{\mathrm T}(z_X)=\tau_2(z_X)+1\), con ambos tiempos infinitos si falta la entrada. Es el caso \(B=2,y=2\) de la fibra física de R20. El único sufijo de certificado empleado es \(2\to1\), de un paso Terras. De aquí sale la ventana exacta

$$
\tau_2(z_X)\in\{8\ell,8\ell+1,\ldots,8\ell+5\}.
$$

Para \(\tau_2=8\ell+d\) el estado \(4\) se lee en \(8\ell+d-1\), y cada estado hasta ese momento sigue por encima de 2. La condición de supervivencia conserva la primera entrada. [R20, soporte y fibra](../../../lean/FirstLandingMass.lean#L176) · [R21, concatenación de sufijo real](../../../lean/OneOddOccupation.lean#L238)

## Desintegración y cota uniforme

Fijamos una palabra \(w\) del primer paso de longitud \(s\) y la palabra \(v_X\) de longitud \(k(X)\) hasta \(z_X\). Esta última termina en 2 y su prefijo de longitud \(k(Y)\) es la palabra de \(Y\). Se descarta el par entero si incumple alguno de los dos requisitos de palabra retenida. En el par restante, los recortes de anillos, supervivencia y bandas son intersecciones de intervalos por las fórmulas afines de cada prefijo. La condición de cambio de techo recorta todavía más la banda de \(z=z_X\) a

$$
\frac{3\cdot2^\ell+1}{4}<z\le2^\ell.
$$

En efecto, \(z_Y=(4z-1)/3>2^\ell\) da el extremo inferior y \(z_Y\le2^{\ell+1}\) es automático cuando \(z\le2^\ell\). Así la celda \(C_c\), con \(c=(w,v_X,\ell)\), es la progresión de módulo \(2\cdot3^{s+k(X)}\) de OCUPACIÓN LARGA recortada a un intervalo y a esa banda. Antes de comprobar el tiempo de llegada se puede omitir el filtro \(G^c\). En el evento de interés, \(t_{\mathrm T}(N)>8\ell\) y \(z_X\ge X^{24/25}\), mientras que \(N\in G\) exigiría \(t_{\mathrm T}(N)\le10.46\log N\le10.46\alpha^2\log X<8(24/25)\log_2 X\). La última comparación es la del plazo ya comprobada en CERTIFICADOS EN PROGRESIÓN. Por ello los originales de la franja pertenecen a \(G^c\) por una inclusión de eventos. [OCUPACIÓN LARGA, progresiones y rango](../OCUPACION_LARGA/RELEVO_COLLATZ.md#horizonte-recuperado-y-estimación-de-reducción) · [Comparación de plazos](../CERTIFICADOS_EN_PROGRESION/RELEVO_COLLATZ.md#una-fracción-positiva-en-una-progresión-larga)

Con \(r=s+k(X)\), \(A=A_X\) y \(B=B_X\) fijos en la palabra, cada \(z\in C_c\) pesa

$$
\omega_c(z)=\frac{3^r}{Z_1(X)(2^Az-B)}
=\frac{1}{Z_1(X)N_c(z)}.
$$

Sea \(F_c(d)\) el subconjunto de \(C_c\) que sigue vivo por encima de \(2\) en \(4\) al tiempo \(8\ell+d-1\), \(0\le d\le5\). La masa buscada queda

$$
\boxed{\displaystyle W_6(X,Y)=\sum_c\sum_{d=0}^5\sum_{z\in F_c(d)}\omega_c(z).}
$$

Las seis fibras son disjuntas por primera entrada. Cada original común determina sus palabras y su banda, incluso si un mismo destino viene de más de un original.

Además, en una palabra fija los originales forman una clase módulo \(2^{A+1}\). La condición de primer aterrizaje en la banda superior limita \(N\) a un intervalo de razón de extremos \(\le4\), pues \(N=(y-f_w)2^{A_w}/3^s\), \(X/2<y\le X\) y \(f_w=O(X^{1/40})\). Por suma armónica en una progresión, la masa total de esa palabra antes de recortar por \(\ell\) o por tiempo es

$$
O\!\left(\frac{2^{-A}+X^{-\alpha}}{Z_1(X)}\right)
=O\!\left(\frac{X^{-19/160}}{\log X}\right),
$$

ya que \(A\ge A_v\ge1.9k(X)\), \(k(X)=\lfloor\log_2X/16\rfloor\) y \(Z_1(X)\asymp\log X\). Es una cota uniforme para la contribución de una palabra, y cualquier familia de \(o(X^{19/160}\log X)\) palabras da \(o(1)\) por esta vía. [OCUPACIÓN LARGA, clases y recortes](../OCUPACION_LARGA/RELEVO_COLLATZ.md#residuo-y-peso-del-tramo-siguiente)

## Cantidad exacta que queda por producir

Pongamos \(M_c=\sum_{z\in C_c}\omega_c(z)\) y \(p_c(d)=\#F_c(d)/\#C_c\), con valor cero en celdas vacías. La razón de pesos dentro de una palabra es \(\le4\) por el mismo recorte del original. Se obtiene la comparación incondicional

$$
\frac14\sum_c M_c\sum_{d=0}^5p_c(d)
\ \le\ W_6(X,Y)\
\le\ 4\sum_c M_c\sum_{d=0}^5p_c(d).
$$

Basta, por ejemplo, una cota \(\sup_{c,d}p_c(d)\le\varepsilon(X)\to0\) uniforme en los umbrales vecinos de interés, porque \(\sum_c M_c\le1\). El requisito agregado exacto es \(\sum_c M_c\sum_{d=0}^5p_c(d)=o(1)\) sobre esos pares de umbrales. Aquí cada \(p_c(d)\) exige una ocupación con supervivencia a tiempo exacto. Un control de cuántos puntos caben en la progresión o de la masa de un intervalo de destino sólo controla \(M_c\). La variación total de primeros aterrizajes compara marginales y en la parte común ya coincide el primer aterrizaje. Para usar variación total sobre un evento de la fibra haría falta una referencia que ya proporcionase la cota de ocupación a ese tiempo. [UMBRAL FIJO, parte común y término entre plazos](../UMBRAL_FIJO/RELEVO_COLLATZ.md#cota-nueva-para-las-franjas-de-cambio)

## Reloj fijo

Con \(k(X)=k(Y)\), el segundo destino y su prefijo coinciden en la parte común. Allí los plazos son iguales y el término entre plazos es cero. La comparación de esa situación está en UMBRAL FIJO. [Cota con reloj fijo](../UMBRAL_FIJO/RELEVO_COLLATZ.md)

## Recibo

- **De Bono, blanco y negro.** Objetivo fijo en el estrato \(a=2\) con descenso de un techo binario y en el peso por original. Se contrastaron simbólicamente los extremos de la ventana y el único cruce \(4\to2\).
- **Rojo, verde y amarillo.** Contar destinos de la banda sólo da masa disponible. Cambiar a una entrada real en \(2\) fija el estado, el reloj y la supervivencia que faltan para una estimación.
- **Azul.** Identidad, cota por palabra y criterio agregado en papel, con las firmas existentes de R20 y R21. La ocupación ponderada de las fibras a esos tiempos queda abierta. Se mantienen NO_DENSITY_THEOREM, NO_RHO_CERTIFICATE, NO_ALMOST_ALL y NO_GLOBAL_COLLATZ_CLAIM para el objetivo de F5.
- Fuentes locales fijadas por SHA-256. UMBRAL FIJO b1a14f086a849cec0e46b4790c1a2ce4740c36eaaf0cef7913a2697ee94e83d2. OCUPACIÓN LARGA 9f4142ce714b61579f7af84f39421a288e3f424a103d46698d71ca2fd7afcd2a.
