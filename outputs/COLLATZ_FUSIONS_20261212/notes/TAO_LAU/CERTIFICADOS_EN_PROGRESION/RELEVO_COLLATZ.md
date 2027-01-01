# RELEVO COLLATZ · Certificados en una progresión

**Delta en papel.** Para todo umbral de referencia \(x\) suficientemente grande, existe un umbral \(X\) entre un número fijo de desplazamientos diádicos de \(x\) y una progresión larga de la reducción de OCUPACIÓN LARGA en \(I_1(X)\) con una fracción positiva de certificados R21 dentro de su plazo, ponderada por sus originales. Además, se verificó un original concreto del complemento de Lau en una progresión de esa reducción. Su segundo destino llega a 1 en 384 pasos Terras, con plazo R21 de 504. [OCUPACIÓN LARGA](../OCUPACION_LARGA/RELEVO_COLLATZ.md) · [Firma de R21](../../../lean/OneOddOccupation.lean#L252)

**Primer bloqueo.** Para cerrar por los certificados R21 falta que la masa total de los originales de las celdas retenidas cuyo segundo destino carece de certificado dentro de su plazo sea \(o(1)\). La cota existencial resta una constante positiva a ese presupuesto en los umbrales seleccionados. Su elección deja abierta la cobertura en el umbral prescrito y en la cadena de F5.

## Peso de cada certificado

Usamos el primer anillo completo \(I_1(X)=[X^\alpha,X^{\alpha^2}]\cap(2\mathbb N+1)\), \(\alpha=1001/1000\), y \(Z_1(X)=\sum_{N\in I_1(X)}1/N\). Cada celda \(C'_{w,v,1}(X)\) de OCUPACIÓN LARGA conserva un prefijo de primer paso \(w\) y un tramo posterior \(v\), con longitudes Syracuse \(s,k\) y registros Terras \(A_w,A_v\) y aditivos \(B_w,B_v\). Desde el original, \(A=A_w+A_v\), el reloj ordinario es \(s+k+A\) y \(B=3^kB_w+2^{A_w}B_v\). Para su segundo destino \(z\) el peso se fija por la identidad exacta

$$
N_{w,v}(z)=\frac{2^Az-B}{3^{s+k}},\qquad
\omega_{w,v}(z)=\frac1{Z_1(X)N_{w,v}(z)}
              =\frac{3^{s+k}}{Z_1(X)(2^Az-B)}.
$$

\(M_{w,v}\) es la suma de \(\omega_{w,v}\) en la celda, y \(c_{w,v}\) es la fracción de esa masa con \(t_{\mathrm T}(z)\le 8\lceil\log_2 z\rceil\). Cada original retenido pertenece a una sola celda de palabras. Los orígenes que coalescen en un mismo \(z\) se cuentan por separado. [OCUPACIÓN LARGA, desintegración y registros](../OCUPACION_LARGA/RELEVO_COLLATZ.md#residuo-y-peso-del-tramo-siguiente)

## Una fracción positiva en una progresión larga

Sea \(G\) el conjunto rápido de Lau, con primera llegada ordinaria a 1 en a lo sumo \(\lfloor10.46\log N\rfloor\) pasos. Fijamos \(g>0\) tal que \(\mu_{1,x}(G)\ge g\) para todo \(x\) suficientemente grande, por el corolario 1.2 y la conversión armónica del relevo inicial. Tomamos un entero fijo \(b\ge1\) tal que \(2^{-b}\le g/4\). La ley diádica de DEFECTO se usa sobre el anillo completo, exclusivamente para descontar los originales con no paso o destino \(\le x2^{-b}\). El coste total de ambos eventos es \(2^{-b}+O(x^{-\eta})\). [Lau, corolario 1.2](https://hexagonmath.org/pdf/2610.00249v2#page=1) · [Conversión armónica](../RELEVO_COLLATZ.md#prueba-del-adaptador) · [DEFECTO, ley diádica](../DEFECTO/RELEVO_COLLATZ.md#prueba-de-la-ley-de-aterrizaje-por-bandas-diádicas)

Recortamos además a \(N\le (x2^{-(b-1)})^{\alpha^2}\). La masa eliminada en el anillo inicial es \(O_b(1/\log x)\), pues se suprime un tramo superior de longitud logarítmica \((b-1)\alpha^2\log 2\). Queda masa al menos \(g/2\) de originales rápidos con paso real y \(x2^{-b}<P_x(N)\le x\). Partimos esos destinos en las \(b\) bandas \((x2^{-r-1},x2^{-r}]\), \(0\le r<b\). Alguna banda carga al menos \(g/(2b)\) bajo la ley del anillo a \(x\).

Para ese \(r\), ponemos \(X=x2^{-r}\). Cada original contado pertenece a \(I_1(X)\), por el recorte superior y porque \(N\ge x^\alpha\ge X^\alpha\). Su primer paso a un impar \(\le X\) es el mismo que a \(x\). Todos los impares anteriores superaban \(x\), mientras que \(P_x(N)\in(X/2,X]\). La comparación de normalizadores \(Z_1(x)/Z_1(X)\to1\), uniforme en este conjunto finito de \(r\), da masa al menos \(g/(4b)\) en el anillo a \(X\).

Al aplicar la selección de palabras y celdas de BANDA y OCUPACIÓN LARGA a esos originales, se pierde a lo sumo la masa excepcional \(O(X^{-\eta'})\) del anillo completo. La exclusión de celdas cortas también acota la masa total de sus originales, con independencia del certificado. Por tanto queda una masa rápida de al menos \(a=g/(8b)\) en las celdas retenidas, para \(x\) suficientemente grande. Es una resta de excepciones del anillo completo. [BANDA, masa de las celdas](../BANDA/RELEVO_COLLATZ.md#presupuesto-sobre-progresiones-largas) · [OCUPACIÓN LARGA, palabras retenidas](../OCUPACION_LARGA/RELEVO_COLLATZ.md#palabras-de-primer-aterrizaje-retenidas)

Cada uno de estos originales tiene una llegada real a 1 por \(G\). Su segundo destino \(z>1\) queda antes de esa primera llegada, porque 1 es fijo en Syracuse. El sufijo real desde \(z\) cuesta como máximo \(10.46\log N\) en ordinario y a lo sumo ese número en Terras. De \(z\ge X^{24/25}\) y \(N\le X^{\alpha^2}\) se obtiene

$$
t_{\mathrm T}(z)\le 10.46\log N
 \le 10.46\alpha^2\log X
 < 8(24/25)\log_2 X
 \le 8\lceil\log_2 z\rceil .
$$

La comparación estricta sigue de \(10.46\alpha^3(7/10)<8(24/25)\), \(\log 2<7/10\). Así se acredita R21 dentro de su propio plazo, usando la continuación efectiva ya garantizada por Lau. [OCUPACIÓN LARGA, rango del segundo destino](../OCUPACION_LARGA/RELEVO_COLLATZ.md#horizonte-recuperado-y-estimación-de-reducción) · [R21, firma del catálogo](../../../lean/OneOddOccupation.lean#L256)

Resulta \(\sum_{w,v} M_{w,v}c_{w,v}\ge a\), con \(\sum_{w,v}M_{w,v}\le1\). Existe una celda larga con \(c_{w,v}\ge a\). Más aún, las celdas con \(c_{w,v}\ge a/2\) tienen masa de originales al menos \(a/2\), porque las otras aportan a la suma de certificados a lo sumo \(a/2\). Esta cota asintótica es de certificados bajo pesos completos de originales, a partir de un subconjunto rápido. [OCUPACIÓN LARGA, tamaño de las progresiones](../OCUPACION_LARGA/RELEVO_COLLATZ.md#horizonte-recuperado-y-estimación-de-reducción)

## Un certificado exacto desde el complemento

Fijamos \(X=2^{64}\), \(w=(2)\), \(v=(2,2,2,2)\) y \(N=17X/16+1=19599665578316398593\). Entonces

$$
y=1+3(N-1)/4=14699749183737298945,\qquad
z=1+3^5(N-1)/4^5=4651092515166879745.
$$

Para todos los reales \(N'/X\in[17/16,69/64]\) se cumplen los límites del primer anillo y el recorte afín de \(w\) en \((X/2,X]\). Las desigualdades se verifican con \(2/3<\log 2<7/10\) y \(u/(1+u)\le\log(1+u)\le u\) para \(u=N'/X-1\). La longitud del intervalo imagen es \(3X/256>X^{3/4}\). El \(N\) concreto está en la clase \(1\bmod 2\cdot4^5\), por lo que las cinco valuaciones son exactamente 2. La progresión resultante es la clase \(1\bmod486\) recortada a \(F_v(J_{w,1})\). El primer paso ocurre en 3 pasos ordinarios. Se satisface \(s=1\le h=1\), \(A_w=2\le3h\), \(k=4\) y \(1.9k\le A_v=8\le2.1k\).

La iteración Terras de \(z\) da la primera visita a 1 en 384 pasos, de ellos 203 con entrada impar. La iteración ordinaria da la primera visita en 587 pasos. Como \(\ell(z)=63\), el plazo del catálogo es 504. Se verificaron las dos primeras visitas por iteración entera y la identidad del aditivo. En el libro siguiente, \(B_z=2^{384}-3^{203}z\).

| Tramo | Syracuse | Terras | Ordinario | Aditivo entero |
|---|---:|---:|---:|---|
| \(N\to y\) | 1 | 2 | 3 | \(1\) |
| \(y\to z\) | 4 | 8 | 12 | \(4^4-3^4\) |
| \(z\to1\) | 203 | 384 | 587 | \(B_z\) |
| \(N\to1\) | 208 | 394 | 602 | \(3^{203}(4^5-3^5)+2^{10}B_z\) |

El original es de \(G^c\), ya que \(N<2^{65}\) y \(10.46\log N<10.46(65)(7/10)<602\). Su certificado aporta exactamente \(1/(NZ_1(X))\) al numerador de la celda. La fracción certificada de la celda es al menos \(1/(NZ_1(X)M_{w,v})\). El primer anillo está contenido en \((X,5X/4)\), porque \(64(\alpha^2-1)(7/10)<1/5\le\log(5/4)\). La clase \(1\bmod2048\) aporta ahí a lo sumo \(1+2^{51}\) originales, cada uno de peso a lo sumo \(1/(XZ_1(X))\). Con \(N<69X/64\), obtenemos la cota finita \(64/[69(1+2^{51})]\) para la fracción certificada, tanto en la celda completa como en su restricción a \(G^c\). La deducción se limita a este original comprobado y sus denominadores finitos.

## Presupuesto que queda abierto

Con los certificados R21 como mecanismo de cierre, el término que falta hacer \(o(1)\) es

$$
\mathcal R(X)=\sum_{w,v}M_{w,v}(1-c_{w,v})
   =\sum_{w,v}\sum_{\substack{z\in C'_{w,v,1}(X)\\t_{\mathrm T}(z)>8\lceil\log_2 z\rceil}}
      \frac1{Z_1(X)N_{w,v}(z)}.
$$

La cota demostrada en el umbral seleccionado es \(\mathcal R(X)\le \sum_{w,v}M_{w,v}-a\). Sea \(\mathcal R^{c}(X)\) la misma suma con la condición adicional \(N_{w,v}(z)\in G^c\), conservando el denominador \(Z_1(X)\). Por concatenación con el certificado de \(z\), ya justificada en el relevo previo, el defecto en la banda superior satisface \(D_1(X)\le\mathcal R^{c}(X)+O(X^{-\eta'})\), con \(\mathcal R^{c}(X)\le\mathcal R(X)\). Así, \(\mathcal R^{c}(X)=o(1)\) es el presupuesto suficiente restringido al complemento. El criterio más ajustado usa el plazo restante exacto en \(z\). El positivo obtenido y el testigo finito de \(G^c\) dejan abierta la estimación \(o(1)\). [OCUPACIÓN LARGA, defecto exacto y criterio suficiente](../OCUPACION_LARGA/RELEVO_COLLATZ.md#horizonte-recuperado-y-estimación-de-reducción)

Las transferencias de Base0 y Base65 se conservan con sus premisas originales. Para contar un caso mediante una transferencia condicional, hay que acreditar la llegada efectiva a 1 de su extremo y comprobar el plazo Terras total desde \(z\). Aquí los casos contados tienen la llegada suministrada por Lau o la llegada comprobada del testigo. [Base0, transferencia y equivalencia residual](../../../lean/Base0TwoResidual.lean#L34) · [Base65, premisa LowResidual0](../../../lean/Base65FiveResidual.lean#L27)

## Recibo

- **De Bono, blanco y negro.** Objetivo fijo en certificados R21 reales y peso \(1/(NZ_1)\). La cola se resta antes de seleccionar un umbral. El paso de umbral conserva el original, la primera entrada y sus libros.
- **Rojo, verde y amarillo.** Se consideró controlar la ocupación de una progresión prescrita o elegir un umbral que conserve una masa de recorridos rápidos. La selección da existencia y una cota cuantitativa, con un contraste físico separado dentro del complemento.
- **Azul.** Demostración en papel y verificación aritmética puntual. Se usa la firma compilada de R21 para el catálogo. La estimación \(o(1)\) sigue abierta. Se mantienen NO_DENSITY_THEOREM, NO_RHO_CERTIFICATE, NO_ALMOST_ALL y NO_GLOBAL_COLLATZ_CLAIM para el objetivo de F5.
- Fuentes locales fijadas por SHA-256. OCUPACIÓN LARGA 9f4142ce714b61579f7af84f39421a288e3f424a103d46698d71ca2fd7afcd2a. BANDA e944075a28f8204f502f667bc93360380ae32e9f2e4128d86d468a706c317d44. DEFECTO bbf96e0f8262360a7848ae13e410091defb99ce3026997725446363df77a61d8. Relevo inicial 1728a119e1007f5758cd386cb9f96dba95810828f0fe6ed1049b7897b04f8a7c.
