# RELEVO COLLATZ · Defecto en los anillos completos

**Delta en papel.** El primer aterrizaje real satisface

$$
\mu_j(T_x<\infty,\ P_x\le 2^{-b}x)=2^{-b}+O(x^{-\eta}),
\qquad j=1,2,\quad b\ge1\ \text{entero},
$$

con error uniforme en \(b\). Esto localiza el defecto de los originales del complemento de Lau, con error aditivo \(2^{-b}+O(x^{-\eta})\), en la banda \(B_{x,b}=D_x\cap(2^{-b}x,x]\). También da un falsador para la dominación global de M5. Para cualquiera de las leyes completas \(\nu_j\), si \(\nu_j\le K_x\rho_x\), entonces \(\liminf K_x\rho_x(D_x\setminus S_x^\cup)\ge1/(31\log 2)\). Para la subley del complemento, pedir que el mismo producto tienda a cero exige ya que toda la masa del complemento tienda a cero. [Relevo anterior](../RELEVO_COLLATZ.md) · F5 · M5

## Dominio y separación de originales

Con \(\alpha=1001/1000\), \(I_j(x)=[x^{\alpha^j},x^{\alpha^{j+1}}]\cap(2\mathbb N+1)\), \(Z_j=\sum_{N\in I_j(x)}1/N\) y \(\mu_j(N)=1/(NZ_j)\) en el anillo completo. \(T_x\) y \(P_x\) son el índice y el destino del primer paso Syracuse de Tao por debajo de \(x\) o igual a \(x\). El tiempo ordinario físico hasta ese mismo impar es \(\tau_x\). En un original sin paso, \(\tau_x=\infty\), y \(P_x=1\) es la marca artificial. Usamos \(m=\lfloor(\log_2 x)/16\rfloor\) y \(H_x=4m\). La prueba anterior da, en las leyes completas, \(1\le T_x\le m\), \(A_m=\sum_{h\le m}a_h\le3m\) y \(\tau_x\le H_x\) salvo un conjunto de masa \(O(x^{-\eta})\). [Tao v7, proposiciones 1.9 y 1.11](https://arxiv.org/html/1909.03562v7#S1.SS3) · [Prueba del horizonte](../RELEVO_COLLATZ.md#prueba-del-adaptador)

\(G\) contiene los impares con llegada ordinaria a 1 en a lo sumo \(\lfloor10.46\log N\rfloor\) pasos. Fijamos el mismo catálogo \(S_x^\cup\) de F5 y \(p_{x,j}=\mu_j(G^c)\). La subley relevante, con el denominador del anillo intacto, es

$$
\lambda_{x,j}(E)=\mu_j(G^c,\ \tau_x\le H_x,\ P_x\in E).
$$

La ley completa es \(\nu_j=(P_x)_*\mu_j\). Para cualquier \(E\subseteq D_x\setminus S_x^\cup\),

$$
0\le \nu_j(E)-\lambda_{x,j}(E)=O(x^{-\eta}).
$$

En efecto, \(1\notin E\), y la diferencia proviene de originales rápidos fuera del catálogo o de paso tardío. El adaptador previo acota ambos eventos por \(O(x^{-\eta})\). Así, sobre estos \(E\) concretos, las dos subleyes difieren en su masa por \(O((\log x)^{-c}+x^{-\eta})\). La proposición 1.11 se aplica sobre los anillos completos. [Relevo anterior, comparación de eventos](../RELEVO_COLLATZ.md#defecto-que-falta-controlar) · [Tao v7, proposición 1.11](https://arxiv.org/html/1909.03562v7#S1.SS3)

## Prueba de la ley de aterrizaje por bandas diádicas

Sea \([U,V]=[x^{\alpha^j},x^{\alpha^{j+1}}]\). Consideramos el evento regular \(1\le T_x\le m,\ A_{T_x-1}\le3m\), cuyo complemento tiene masa \(O(x^{-\eta})\) por el horizonte previo. Fijamos un prefijo de \(s<m\) valuaciones positivas \((a_1,\ldots,a_s)\) con \(A_s\le3m\). Las ecuaciones exactas son \(2^{A_i}Y_i(t)=3^i t+B_i\), con \(Y_0(t)=t\), \(B_0=0\) y \(B_{i+1}=3B_i+2^{A_i}\). Cada \(Y_i(t)\) es afín creciente. La condición \(Y_i(t)>x\) para \(0\le i\le s\) recorta \([U,V]\) a un intervalo.

Los originales que realizan ese prefijo forman una clase módulo \(2^{A_s+1}\). Para comprobar la inducción, en la clase del prefijo escribimos \(N=N_0+2^{A_s+1}z\). Entonces

$$
\frac{3Y_s(N)+1}{2}=\frac{3Y_s(N_0)+1}{2}+3^{s+1}z .
$$

La pendiente es impar. La condición \(a_{s+1}\ge k\) selecciona una clase módulo \(2^{A_s+k}\) en \(N\), y \(a_{s+1}=k\) selecciona una clase módulo \(2^{A_s+k+1}\). Para \(s=0\), la clase inicial es la de los impares.

Partimos el intervalo de supervivencia por el valor entero

$$
k(t)=\left\lceil\log_2\frac{3Y_s(t)+1}{x}\right\rceil .
$$

Cada parte \(J\) es un intervalo por monotonía. En él, el paso en \(s+1\) equivale a \(a_{s+1}\ge k\). El paso con destino \(\le x2^{-b}\) equivale a \(a_{s+1}\ge k+b\). Por tanto, en \(J\) las dos masas originales, antes de dividir por \(Z_j\), se calculan sobre clases de módulos \(d=2^{A_s+k}\) y \(2^bd\). Para cualquier clase módulo \(d\), la suma de \(1/N\) en \(J\subseteq[U,V]\) es \(d^{-1}\int_Jdt/t+O(U^{-1})\). El error es uniforme en \(d\) y en los extremos abiertos o cerrados, por la discrepancia \(O(1)\) del conteo de una progresión y sumación de Abel. Así, en cada celda, la segunda masa es \(2^{-b}\) por la primera, con error aditivo \(O(U^{-1})\).

Hay a lo sumo \(2^{3m}\) prefijos incluido el vacío, por el conteo de composiciones con suma \(\le3m\). Cada prefijo tiene \(O(\log x)\) valores de \(k\), ya que \(x<Y_s(t)\le 3^s(V+1)\). Los eventos de cruce de las celdas son disjuntos, puesto que cada \(N\) tiene un primer paso, un prefijo real y un único \(k(N)\). La suma de errores normalizada es \(O(2^{3m}\log x/(U Z_j))=O(x^{-13/16})\), usando \(Z_j\asymp\log x\) y \(U\ge x\). Al añadir la masa excepcional se obtiene la ley anunciada, con \(\eta>0\) reducido si hace falta. Se conserva la multiplicidad original dentro de cada celda y de cada destino.

## Falsador de la referencia global

**Testigo físico.** Para \(x=204/5\), \(N=41\) está en \(I_1(x)\). En efecto, \(3<\log x<4\) y

$$
\tfrac4{1000}<\tfrac1{205}\le \log(205/204)\le\tfrac1{204}
<3(\alpha^2-1).
$$

El primer paso Syracuse es \(41\mapsto31\), con \(3\cdot41+1=4\cdot31\). La verificación exacta hasta la primera visita a 1 dio los registros siguientes. En cada tramo \(B\) satisface \(2^AY=3^s N_{\rm tramo}+B\), con \(s\) Syracuse, \(A\) Terras y \(s+A\) ordinario.

| Tramo | Syracuse | Terras | Ordinario | \(B\) |
|---|---:|---:|---:|---:|
| \(41\to31\) | 1 | 2 | 3 | 1 |
| \(31\to1\) | 39 | 67 | 106 | 21944742846088148651 |
| \(41\to1\) | 40 | 69 | 109 | 91831526537371570871 |

Se contrastaron las primeras visitas con las dos iteraciones, ordinaria y Terras, y con el registro Syracuse. El aditivo desde el original es \(3^{39}+4B_{\rm sufijo}\). La lista de valuaciones del sufijo permite reproducir el recorrido.

    1,1,1,1,2,2,1,2,1,1,2,1,1,1,2,3,1,1,2,1,2,1,1,1,1,1,3,1,1,1,4,2,2,4,3,1,1,5,4

Como \(67>8\lceil\log_2 31\rceil=40\), el destino 31 queda fuera de \(S_x^\cup\) para todo \(x\ge31\). El original 41 pertenece a \(G^c\), porque \(109>10.46\log 41\). La trayectoria llega a 1 y falla el certificado de banda por longitud. El uso asintótico de 31 se limita a su peso en la referencia de destinos. [Firma de R21](../../../lean/OneOddOccupation.lean#L256)

**Fallo de la dominación con presupuesto pequeño.** Escribimos \(\gamma_x=\rho_x(D_x\setminus S_x^\cup)\), con \(\rho_x(y)\) proporcional a \(1/y\) en \(D_x\), y \(Z_{x,b}=\sum_{y\in B_{x,b}}1/y\). Para \(b\) fijo, \(Z_{x,b}=\frac b2\log 2+O(2^b/x)\). Si una subley \(\sigma\) en \(D_x\) satisface \(\sigma\le K_x\rho_x\), sumar en \(B_{x,b}\) y usar \(\gamma_x\ge\rho_x(\{31\})\) da la desigualdad exacta

$$
K_x\gamma_x\ \ge\ \frac{\sigma(B_{x,b})}{31Z_{x,b}}.
$$

Para \(\sigma=\nu_j\) y \(b=1\), la ley de aterrizaje da \(\nu_j(B_{x,1})=1/2+O(x^{-\eta})\). Se deduce \(\liminf K_x\gamma_x\ge1/(31\log 2)\). Para \(\sigma=\lambda_{x,j}\),

$$
K_x\gamma_x\ \ge\
\frac{(p_{x,j}-2^{-b}-C x^{-\eta})_+}{31Z_{x,b}}
$$

para alguna constante \(C\) independiente de \(b\). Si el producto tendiera a cero a lo largo de una cadena, entonces \(\limsup p_{x,j}\le 2^{-b}\) para todo \(b\) fijo, y por tanto \(p_{x,j}\to0\) a lo largo de esa cadena. La obstrucción afecta a exigir dominación en todo \(D_x\) y pagar todo \(\gamma_x\). La masa real de los aterrizajes malos a escala creciente sigue abierta. M5, dominación de todas las fibras

## Primera estimación abierta

Sea \(r_{x,j}=\mu_j(G^c,T_x<\infty,P_x\notin S_x^\cup)\) y \(E_{x,b}=B_{x,b}\setminus S_x^\cup\). Lo probado entrega el presupuesto

$$
0\le r_{x,j}-\lambda_{x,j}(E_{x,b})\le 2^{-b}+O(x^{-\eta}).
$$

Para obtener defecto tendente a cero en una cadena basta y es necesario demostrar, para cada \(b\ge1\) fijo, la estimación

$$
\boxed{\displaystyle
\frac{1}{Z_1}
\sum_{\substack{N\in I_1(x)\cap G^c,\ \tau_x(N)\le H_x\\
                x2^{-b}<P_x(N)\le x,\ P_x(N)\notin S_x^\cup}}\frac1N=o(1).
}
$$

Se toma primero el límite en la cadena y después \(b\to\infty\). Para el presupuesto inferior por cortes del relevo anterior, basta anular los promedios ponderados de estas masas sobre una misma subsecuencia de cortes. El error \(2^{-b}\) sigue siendo aditivo después de promediar. Por el horizonte y el error de \(G\) fuera del catálogo, el defecto del evento de captura con certificado de F5 es \(r_{x,j}+O(x^{-\eta})\). Una cota inferior positiva de recorridos certificados permite todavía que ese defecto sea positivo. [Relevo anterior, presupuesto en cortes](../RELEVO_COLLATZ.md#defecto-que-falta-controlar)

## Recibo

- **De Bono, blanco y negro.** Se fijaron los anillos completos, el catálogo reunido y el mismo peso por original. Se contrastó una sola trayectoria, desde 41, y se probó la ley diádica mediante clases de residuos y sus errores armónicos.
- **Rojo, verde y amarillo.** Se consideraron la dominación global y la restricción a una banda de aterrizaje. La comparación con el único destino 31 descarta el presupuesto global bajo las hipótesis indicadas. La localización por bandas conserva el defecto real y permite controlar por separado los aterrizajes muy por debajo del umbral.
- **Azul.** Prueba en papel y verificación aritmética puntual. Lean aporta las firmas de los padres compilados, sin nueva formalización. El estado abierto es la suma armónica de la caja. Se mantienen NO_DENSITY_THEOREM, NO_RHO_CERTIFICATE, NO_ALMOST_ALL y NO_GLOBAL_COLLATZ_CLAIM para el objetivo de F5.
- Fuentes locales fijadas por SHA-256. F5 e9b73cfa2f7cdf992793e4181b3a15b59bf863e7481893bcfaad63302bea8e4d. Relevo anterior 1728a119e1007f5758cd386cb9f96dba95810828f0fe6ed1049b7897b04f8a7c.
