# RELEVO COLLATZ · Ocupación de la banda superior

**Delta en papel.** Para \(x\ge 2^{16}\), cada primer aterrizaje real en \(E_x=((x/2,x]\cap(2\mathbb N+1))\setminus S_x^\cup\) procede de un original del complemento de Lau, en ambos anillos de Tao. El defecto de esa subley, con el horizonte y el denominador del anillo completo, es un promedio de ocupaciones de \(E_x\) en progresiones de destinos, con pesos explícitos de los prefijos y error \(O(x^{-\eta'})\). Se pueden descartar los intervalos de longitud menor que \(x^{3/4}\) por un coste \(O(x^{-1/4})\). F5 · [Relevo del defecto](../DEFECTO/RELEVO_COLLATZ.md)

**Primer bloqueo.** Falta demostrar que, para cada \(\epsilon>0\), la masa ponderada de las progresiones largas donde más de una fracción \(\epsilon\) de destinos queda fuera del catálogo tiende a cero. La progresión, sus extremos y su peso se obtienen del prefijo real. La falta de la estimación está en la ocupación por el catálogo dentro de esas progresiones. [Estimación abierta](#primera-estimación-abierta)

## Dominio y separación exacta de Lau

En cada anillo \(I_j(x)=[x^{\alpha^j},x^{\alpha^{j+1}}]\cap(2\mathbb N+1)\), con \(j=1,2\) y \(\alpha=1001/1000\), se pesa cada original \(N\) con \(1/(NZ_j)\), \(Z_j=\sum_{N\in I_j(x)}1/N\). Fijamos \(B_x=(x/2,x]\cap(2\mathbb N+1)\) y el catálogo de bandas reunido \(S_x^\cup\) de F5. Para \(y>1\) su certificado exige llegar a 1 en a lo sumo \(8\lceil\log_2 y\rceil\) pasos Terras. Cada \(y\) se lee en su propia banda diádica, incluso cuando \(B_x\) corta dos bandas. \(G\) es el conjunto de originales impares con llegada ordinaria a 1 en a lo sumo \(\lfloor10.46\log N\rfloor\) pasos. F5 · [R21, firma del catálogo](../../../lean/OneOddOccupation.lean#L252) · [Lau, corolario 1.2](https://hexagonmath.org/pdf/2610.00249v2#page=1)

Si un \(N\in G\cap I_j(x)\) llega por primera vez bajo \(x\) en un impar \(y\in B_x\), su sufijo hasta la primera visita a 1 conserva ese mismo \(N\). El sufijo tiene como máximo \(10.46\log N\) pasos ordinarios y a lo sumo ese número en Terras. Para \(x\ge2^{16}\),

$$
10.46\log N
 \le 10.46\alpha^3\log x
 < \tfrac{15}{2}\log_2 x
 \le 8(\log_2 x-1)
 < 8\log_2 y .
$$

La comparación estricta usa \(10.46\alpha^3(7/10)<15/2\) y \(\log 2<7/10\). Luego \(y\in S_x^\cup\). En particular, ningún original rápido puede contribuir a \(E_x\), sin excepción probabilística en esta banda. La marca artificial \(P_x=1\) queda fuera de \(B_x\) para estos \(x\). [Relevo previo, criterio de sufijo](../RELEVO_COLLATZ.md#prueba-del-adaptador)

Escribimos \(T_x\) para el índice de primer paso Syracuse, \(P_x\) para su destino y \(\tau_x\) para el tiempo ordinario hasta ese mismo impar. Usamos \(m=\lfloor(\log_2 x)/16\rfloor\) y \(H_x=4m\). El defecto estudiado es

$$
D_j(x)=\mu_j(G^c,\ \tau_x\le H_x,\ P_x\in E_x)
      =\mu_j(\tau_x\le H_x,\ P_x\in E_x).
$$

La estimación previa en los anillos completos da \(1\le T_x\le m\) y \(A_m=\sum_{i=1}^m a_i\le3m\) salvo masa \(O(x^{-\eta})\). El traslado entre \(D_1\) y \(D_2\) usa la proposición 1.11 sobre el mismo \(E_x\), con error \(O((\log x)^{-c}+x^{-\eta})\) por variación total y horizonte. La masa de banda de la ley completa no se aplica a la subley del complemento. [Tao v7, proposición 1.11](https://arxiv.org/html/1909.03562v7#S1.SS3) · [Prueba del horizonte](../RELEVO_COLLATZ.md#prueba-del-adaptador)

## Desintegración exacta por prefijos

Sea \(w=(a_1,\ldots,a_s)\) una palabra de valuaciones positivas, \(1\le s\le m\), \(A=A_s\le3m\). Para cada prefijo de longitud \(i\), la igualdad física es \(2^{A_i}Y_i(N)=3^iN+B_i\), con \(B_0=0\) y \(B_{i+1}=3B_i+2^{A_i}\). Para el tramo completo ponemos \(F_w(t)=(3^st+B_s)/2^A\) y \(f_w=B_s/2^A\). El reloj Syracuse es \(s\), el reloj Terras es \(A\) y el ordinario es \(s+A\). Sea \(I_{w,j}^{\mathbb R}\) el intervalo real del anillo recortado por \(Y_i(t)>x\) para \(0\le i<s\), calculando \(Y_i\) con las fórmulas afines de los prefijos. Definimos

$$
J_{w,j}=F_w(I_{w,j}^{\mathbb R})\cap(x/2,x],\qquad
C_{w,j}=J_{w,j}\cap(c_w+2\cdot3^s\mathbb Z).
$$

La clase \(c_w\) se obtiene de cualquier original con esa palabra de valuaciones. En efecto, tales originales forman una clase módulo \(2^{A+1}\) por la inducción del relevo anterior. Incrementar el original en \(2^{A+1}\) incrementa el destino en \(2\cdot3^s\). Recíprocamente, para \(y\in C_{w,j}\) se obtiene el original impar único de esa palabra

$$
N_w(y)=\frac{2^Ay-B_s}{3^s}.
$$

La clase asegura la integridad y las valuaciones exactas, y \(J_{w,j}\) asegura el anillo, la supervivencia hasta \(s-1\) y el primer aterrizaje en la banda en \(s\). El tiempo \(s+A\) cabe en \(H_x\). El mismo \(y\) puede aparecer en varias \(C_{w,j}\). Sus preimágenes se acumulan por separado, y ningún original aparece en dos palabras de primer paso. [Relevo del defecto, inducción de clases](../DEFECTO/RELEVO_COLLATZ.md#prueba-de-la-ley-de-aterrizaje-por-bandas-diádicas)

Con el valor de \(N_w(y)\), el defecto queda

$$
D_j(x)=\frac1{Z_j}\sum_w\frac{3^s}{2^A}
      \sum_{y\in C_{w,j}\cap E_x}\frac1{y-f_w}
      +O(x^{-\eta}).
$$

La suma sin el error es exactamente la restricción a las palabras fijadas. El error corresponde a los originales de paso fuera de esa restricción. Para \(y\in E_x\) la exclusión exacta de \(G\) ya está demostrada. Al reconstruir desde el mismo original una concatenación con un sufijo de registro \((s',A',B')\), el reloj ordinario es \(s+A+s'+A'\) y el aditivo es \(3^{s'}B_s+2^AB'\). [Relevo anterior, composición](../RELEVO_COLLATZ.md#registros-del-mismo-original)

## Presupuesto sobre progresiones largas

En la banda, \(0\le f_w\le \sum_{i=0}^{s-1}3^i<3^s\le x^{1/10}\), de modo que cambiar \(1/(y-f_w)\) por \(1/y\) tiene error relativo uniforme \(O(x^{-9/10})\). Para cada celda fijamos la ocupación y el peso

$$
d_{w,j}(x)=\frac{\sum_{y\in C_{w,j}\cap E_x}1/y}
                 {\sum_{y\in C_{w,j}}1/y},\qquad
\beta_{w,j}(x)=\frac{2^{-A}}{2Z_j}\int_{J_{w,j}}\frac{dy}{y},
$$

con ocupación cero si \(C_{w,j}\) es vacío. La clase módulo \(2\cdot3^s\) da

$$
\sum_{y\in C_{w,j}}\frac1y=\frac1{2\cdot3^s}\int_{J_{w,j}}\frac{dy}{y}+O(x^{-1})
$$

por sumación de Abel y la discrepancia \(O(1)\) del conteo de una progresión. El error agregado, tras multiplicar por \(3^s2^{-A}/Z_j\), es \(O(3^m/(xZ_j))\) porque, a longitud fija \(s\), la suma de \(2^{-A}\) sobre todas las palabras es 1. La misma suma demuestra \(\sum_w\beta_{w,j}=O(1)\), usando \(Z_j\asymp\log x\). Para las celdas con \(|J_{w,j}|<x^{3/4}\), la integral es a lo sumo \(2x^{-1/4}\), de modo que su masa combinada es \(O(x^{-1/4})\).

Por tanto, con alguna \(\eta'>0\),

$$
\boxed{\displaystyle
D_j(x)=\sum_{w:\,|J_{w,j}|\ge x^{3/4}}
         \beta_{w,j}(x)d_{w,j}(x)+O(x^{-\eta'}).
}
$$

Cada progresión conservada tiene \(\gg x^{13/20}\) puntos, pues \(|J_{w,j}|\ge x^{3/4}\) y el módulo es \(\le2x^{1/10}\). La comparación \(\tfrac12 q_{w,j}\le d_{w,j}\le2q_{w,j}\), para \(q_{w,j}=\#(C_{w,j}\cap E_x)/\#C_{w,j}\), vale porque \(1/y\) varía por un factor a lo sumo dos en la banda. Estos cocientes cuentan destinos dentro de cada progresión. La ponderación \(\beta_{w,j}\) reconstruye la masa de los originales.

## Comprobación exacta

Para \(x=2^{16}\), la palabra \(w=(2)\) admite los originales \(66561\) y \(66569\) en \(I_1(x)\), con destinos \(49921\) y \(49927\) en \(B_x\). El registro de cada uno es \((s,A,B_s)=(1,2,1)\) y el tiempo ordinario es 3. Se comprobó el anillo por \((16/1000)(7/10)<u/(1+u)\le\log(1+u)\le u<16(\alpha^2-1)(2/3)\), con \(u=N/x-1\) y \(2/3<\log 2<7/10\). El destino intermedio \(49923\) pertenece al mismo intervalo real \(J_{w,1}\), pero su inverso formal es \(199691/3\), que falla la clase. La comprobación verifica el recorte, la progresión de paso 6 y el libro de cada original. La ocupación asintótica de \(E_x\) sigue abierta.

## Primera estimación abierta

Para una cadena de F5 y cada \(\epsilon>0\) fijo, la estimación que falta es

$$
\boxed{\displaystyle
\sum_{\substack{w:\,|J_{w,1}|\ge x^{3/4}\\
                \#(C_{w,1}\cap E_x)>\epsilon\,\#C_{w,1}}}
       \beta_{w,1}(x)=o(1).
}
$$

Es necesaria y suficiente para \(D_1(x)\to0\) en la banda superior. Si la suma tiende a cero, el resto del promedio cuesta a lo sumo \(2\epsilon\sum_w\beta_{w,1}\), más el error demostrado. Recíprocamente, cada palabra de la suma contribuye al promedio al menos \((\epsilon/2)\beta_{w,1}\). La hipótesis de Lau garantiza un conteo acumulado de originales rápidos. Falta un control de los certificados de F5 en el promedio de estas progresiones e intervalos. La estabilidad de Tao compara las dos leyes completas y conserva esa obligación. [Lau, corolario 1.2](https://hexagonmath.org/pdf/2610.00249v2#page=1) · [Tao, proposición 1.11](https://arxiv.org/html/1909.03562v7#S1.SS3)

## Recibo

- **De Bono, blanco y negro.** Objetivo acotado a \(b=1\), con pesos de los anillos completos y catálogo invariable. Se comprobó un recorte con dos puntos de una misma clase y un punto intermedio inadmisible. Pasar de un intervalo continuo a una ocupación exige conservar la congruencia.
- **Rojo, verde y amarillo.** Se contrastaron usar la masa marginal de la banda y desintegrar por palabras de primer paso. La primera vía deja indeterminado el reparto certificado de la subley. La segunda conserva el libro y permite excluir celdas cortas antes de pedir la ocupación.
- **Azul.** Prueba en papel y comprobación racional puntual. Se usa la firma existente de R21. La estimación en caja queda abierta en papel y sin formalización nueva. Se conservan NO_DENSITY_THEOREM, NO_RHO_CERTIFICATE, NO_ALMOST_ALL y NO_GLOBAL_COLLATZ_CLAIM para el objetivo de F5.
- Fuentes locales fijadas por SHA-256. F5 e9b73cfa2f7cdf992793e4181b3a15b59bf863e7481893bcfaad63302bea8e4d. Relevo del defecto bbf96e0f8262360a7848ae13e410091defb99ce3026997725446363df77a61d8. Relevo inicial 1728a119e1007f5758cd386cb9f96dba95810828f0fe6ed1049b7897b04f8a7c.
