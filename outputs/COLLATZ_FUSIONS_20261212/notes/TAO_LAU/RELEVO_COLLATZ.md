# RELEVO COLLATZ

**Prueba exacta en papel.** Para \(x\) suficientemente grande, en cada anillo de Tao una fracción armónica de al menos \(2/D_A-O(1/\log x)\) de los originales impares aterriza físicamente en el catálogo reunido de F5 en a lo sumo \(4\lfloor(\log_2 x)/16\rfloor\) pasos ordinarios. Por tanto,

$$
\kappa_x\le 1-\frac{2}{D_A}+O\big((\log x)^{-1}\big).
$$

Aquí \(D_A\) es la constante del corolario 1.2 de Lau y \(\kappa_x\) es la masa de F5 bajo la primera ley. La misma cota vale para la segunda ley. La prueba también acota por \(O(x^{-\eta})\), con \(\eta>0\), la masa de los originales sin primer paso finito o con paso posterior a ese horizonte. F5 · [Lau, corolario 1.2](https://hexagonmath.org/pdf/2610.00249v2#page=1)

**Primer bloqueo abierto.** Falta hacer pequeña la masa armónica de las fibras de aterrizaje fuera del catálogo entre los originales que quedan tras retirar el conjunto rápido de Lau. Basta que el promedio ponderado en los cortes de F5 tenga límite inferior cero. La cota demostrada deja margen para un defecto constante. **Lean.** Se usa la firma existente de R21 para el catálogo. El adaptador tiene una prueba en papel. La estimación residual sigue abierta. [R21, firma del catálogo](../../lean/OneOddOccupation.lean#L252) · M5

## Leyes y certificados

Sea \(\alpha=1001/1000\). Para \(j=1,2\), \(I_j(x)\) contiene los impares positivos de \([x^{\alpha^j},x^{\alpha^{j+1}}]\). La ley \(\mu_j\) asigna a cada original \(N\in I_j(x)\) el peso \((1/N)/\sum_{M\in I_j(x)}1/M\). Escribimos \(T_x\) para el primer índice Syracuse que alcanza un impar \(\le x\), \(P_x=\operatorname{Pass}_x\) para el valor correspondiente y \(\nu_j=(P_x)_*\mu_j\). La proposición 1.11 da \(\mu_j(T_x=\infty)=O(x^{-c})\) y \(d_{\rm TV}(\nu_1,\nu_2)=O((\log x)^{-c})\) para algún \(c>0\). Usamos la convención \(L^1\) de Tao para \(d_{\rm TV}\). Si \(T_x=\infty\), \(P_x=1\) es la marca artificial y se cobra en el término de fallo de paso. [Tao v7, ecuaciones (1.9)–(1.10) y proposición 1.11](https://arxiv.org/html/1909.03562v7#S1.SS3)

En \(D_x=\{1\le y\le x:y\text{ impar}\}\), conservamos exactamente el catálogo \(S_x^\cup\) de F5. Para \(y>1\), pertenecer equivale a disponer de un recorrido Terras hasta 1 en a lo sumo \(8\lceil\log_2 y\rceil\) pasos. Se añade \(1\) con sufijo vacío. Definimos \(E_x=\{T_x<\infty,\ P_x\in D_x\setminus S_x^\cup\}\). Como \(1\in S_x^\cup\), \(\mu_1(E_x)=\nu_1(D_x\setminus S_x^\cup)=\kappa_x\). En la suma de una fibra se incluyen por separado los pesos de todos sus originales. F5 · [R21, `mem_S_L`](../../lean/OneOddOccupation.lean#L256)

## Prueba del adaptador

**Masa de originales rápidos.** Sea \(G\) el conjunto de impares positivos \(N\) que llegan a 1 en a lo sumo \(\lfloor10.46\log N\rfloor\) pasos ordinarios. Con \(c_A=1/D_A\), el corolario de Lau da \(C(t)=\#\{N\in G:N\le t\}\ge c_A t-O(1)\). Su teorema 1.3 cuenta predecesores impares de un objetivo entero positivo fijo \(t\) con \(3\nmid t\), y en Syracuse alcanza la parte impar de \(t\). Aquí se usa solo el objetivo \(t=1\). Para \(U=x^{\alpha^j}\), \(V=U^\alpha\), Abel da

$$
\begin{aligned}
\sum_{U<N\le V,\,N\in G}\frac1N
 &=\frac{C(V)}V-\frac{C(U)}U+\int_U^V\frac{C(t)}{t^2}\,dt\\
 &\ge c_A\log(V/U)-O(1).
\end{aligned}
$$

El denominador impar es \(\frac12\log(V/U)+O(U^{-1})\), también al incluir la frontera inferior. Por tanto \(\mu_j(G)\ge 2c_A-O(1/\log x)\). Esta aplicación de Abel cuenta el original \(N\) en su anillo. [Lau, corolario 1.2 y teorema 1.3](https://hexagonmath.org/pdf/2610.00249v2#page=1)

**Paso corto sin caer por debajo de \(x^{19/20}\).** Fijamos \(m=\lfloor(\log_2 x)/16\rfloor\) y \(Q=2^{3m}\). En cada clase impar módulo \(Q\), la suma de \(1/N\) en \([U,V]\) es \(Q^{-1}\log(V/U)+O(U^{-1})\) por comparación con la integral de la función decreciente. Sumando los errores y normalizando, el error \(L^1\) respecto a la ley uniforme impar es \(O(Q/(U\log(V/U)))=O(Q^{-1})\), pues \(Q^2\le x^{3/8}\). Se cumple la hipótesis de la proposición 1.9 con \(n=m\), \(n'=3m\), \(c_0=1\). Así, las primeras \(m\) valuaciones \(a_h=v_2(3\operatorname{Syr}^{h-1}(N)+1)\) tienen distancia \(O(2^{-c_1m})\) a \(m\) geométricas independientes de ley \(\Pr(a=k)=2^{-k}\), \(k\ge1\). [Tao v7, proposición 1.9](https://arxiv.org/html/1909.03562v7#S1.SS2)

Escribimos \(A_m=\sum_{h=1}^m a_h\). Excepto en un evento de masa \(O(x^{-\eta})\) en cada ley, se tiene

$$
\tfrac74m\le A_m\le 3m,\qquad
\max_{h\le m}a_h\le \tfrac1{20}\log_2 x.
$$

Para la ley geométrica, la función generadora exponencial es \(e^s/(2-e^s)\) para \(s<\log 2\), y la derivada de su logaritmo en 0 es 2. Markov exponencial con \(s\) pequeño positivo y negativo da \(O(e^{-c_2m})\) para las dos colas de la suma, ya que \(7/4<2<3\). La unión sobre las coordenadas da \(O(m x^{-1/20})\) para la cola del máximo. Se añade el error de variación total. Sea \(W_x\) el evento donde valen las tres desigualdades.

Cada paso Syracuse satisface \(2^{a_h}Y_h=3Y_{h-1}+1\) con \(Y_0=N\). Al iterar, el término aditivo normalizado por \(2^{A_m}\) es una suma de \(m\) términos acotada por \(\sum_{h=0}^{m-1}3^h<3^m\). En \(W_x\), usando \(3^5<2^8\) y \(N\le x^{\alpha^3}\),

$$
Y_m\le 2^{-(3/20)m}x^{\alpha^3}+3^m
    =O\big(x^{\alpha^3-3/320}+x^{1/10}\big)<x
$$

para \(x\) suficientemente grande, pues \(\alpha^3-3/320<1\). Entonces \(1\le T_x\le m\). El impar anterior a \(Y_{T_x}\) está por encima de \(x\), de donde

$$
x\ge Y_{T_x}=\frac{3Y_{T_x-1}+1}{2^{a_{T_x}}}>x^{19/20}.
$$

El tiempo ordinario físico hasta ese impar es \(\tau_x=T_x+A_{T_x}\le4m=:H_x\). Fuera de paso se define \(\tau_x=\infty\). Así \(\mu_j(\tau_x>H_x)=O(x^{-\eta})\), incluyendo el fallo de paso sin doble cómputo.

**Sufijo real desde el aterrizaje.** En \(G\cap W_x\), el destino impar \(y=Y_{T_x}\) aparece antes o en la primera visita a 1 del mismo \(N\). En efecto, la primera visita a 1 ya sería un paso bajo el umbral si el paso aún no hubiera ocurrido. El resto del recorrido hasta 1 cuesta como máximo \(10.46\log N\) pasos ordinarios, y cada paso Terras del sufijo consume al menos uno ordinario. La holgura exacta es

$$
10.46\alpha^3\log 2 < 8\cdot\tfrac{19}{20},\qquad
10.46\log N < 8\log_2 y \le 8\lceil\log_2 y\rceil.
$$

Basta \(\log 2<7/10\), que resulta de sumar los cuatro primeros términos de la serie de \(\exp(7/10)\), y la comparación racional del recibo. Concluimos \(y\in S_x^\cup\). La masa de \(G\cap W_x\) es al menos \(2c_A-O(1/\log x)-O(x^{-\eta})\) por sustracción de excepciones. El argumento admite correlación arbitraria entre ser rápido y el prefijo Syracuse. Para todo original con \(\tau_x\le H_x\) y \(y\in S_x^\cup\), el reloj ordinario común de llegada a 1 está acotado por \(H_x+16\lceil\log_2 x\rceil\).

## Registros del mismo original

En un tramo real entre impares, registramos \(s\) pasos Syracuse, \(A\) divisiones por 2, \(s+A\) pasos ordinarios y el aditivo entero \(B\) en \(2^A Y=3^s N+B\). El reloj Terras de ese tramo es \(A\). Se parte de \((s,A,B)=(0,0,0)\) y en el siguiente paso de valuación \(a\) se actualiza a \((s+1,A+a,3B+2^A)\). Componer prefijo y sufijo da

$$
(s,A,B)=\big(s_p+s_s,\ A_p+A_s,\ 3^{s_s}B_p+2^{A_p}B_s\big).
$$

El aditivo en la convención normalizada de R21 es \(B/3^s\). Si M5 extiende a un original par \(n=2^vN\), se anteponen las \(v\) divisiones por 2 con registro \((0,v,0)\). El tiempo ordinario desde \(n\) es \(v+s+A\) y el aditivo entero es \(2^vB\). La medida conserva \(1/n=2^{-v}/N\) por original. [R21, registro y composición](../../lean/OneOddOccupation.lean#L232) · M5, capas diádicas

## Defecto que falta controlar

Definimos \(r_x=\mu_1(G^c\cap E_x)\). Lo probado da la comparación exacta de eventos y su error cuantitativo

$$
0\le \kappa_x-r_x=\mu_1(G\cap E_x)\le \mu_1(W_x^c)=O(x^{-\eta}).
$$

En el segundo anillo, la masa real de \(E_x\) difiere de \(\kappa_x\) en a lo sumo \(d_{\rm TV}(\nu_1,\nu_2)\). Todo original sin certificado a tiempo queda cubierto por \(E_x\) o por \(\tau_x>H_x\). Por tanto, con \(R_x=16\lceil\log_2 x\rceil\),

$$
\mu_2(N\text{ sin llegada a }1\text{ en }\le H_x+R_x)
 \le r_x+O\big(x^{-\eta}+(\log x)^{-c}\big).
$$

En una cadena admisible \(x_{i+1}=x_i^\alpha\) ponemos \(m_i=\sum_{N\in I_2(x_i)}1/N\). Para cerrar el presupuesto de M5 en los extremos de anillos completos basta probar, para alguna cadena,

$$
\boxed{\displaystyle \liminf_{J\to\infty}
     \frac{\sum_{i=0}^J m_i r_{x_i}}{\sum_{i=0}^J m_i}=0.}
$$

En estos cortes, \(\sum_{i=0}^Jm_i\) crece como la mitad de la suma armónica de todos los originales hasta el corte. Se asigna cada frontera a un solo anillo. La masa del tramo inicial y del ajuste por fronteras es acotada, pues la suma de los pesos de las posibles fronteras es finita. Los promedios ponderados de \(O(x_i^{-\eta})\) y \(O((\log x_i)^{-c})\) tienden a cero, al separar cualquier número fijo de primeros anillos. En consecuencia, la caja equivale a pedir defecto inferior cero para la masa de aterrizajes malos ponderada en estos cortes. Es el requisito de este presupuesto por subsecuencia. F5 formula la condición suficiente más fuerte \(\kappa_{x_i}\to0\). F5 · M5, presupuesto ponderado

**Contraste racional.** Si se intentara amplificar la fracción positiva repitiendo el transporte, basta un espacio abstracto con dos clases originales de masa \(1/2\) cada una. En todas las escalas una clase aterriza en el símbolo certificado \(g\) y la otra en \(b\). El transporte conserva ambos símbolos. Las dos leyes son \((1/2,1/2)\), la variación total y el fallo de paso son cero, y el defecto permanece \(1/2\) al repetir. Esto refuta la amplificación a partir de las marginales y la estabilidad, incluso con captura positiva. Es un modelo de leyes, ajeno a las órbitas de Collatz. Para una amplificación hace falta una estimación sobre la masa de originales todavía excluida. [Tao v7, alcance de la proposición 1.11](https://arxiv.org/html/1909.03562v7#S1.SS3)

## Recibo de la ronda

- **Blanco y negro.** Se cotejaron los enunciados de Tao v7 1.9 y 1.11 y de Lau 1.2 y 1.3. La cota de Lau es de conteo inicial de impares. Su paso a pesos armónicos se hizo sobre los originales. El primer fallo de la amplificación es la ausencia de control en la masa residual.
- **Rojo y verde.** La intuición fue que la holgura de reloj permitiría seguir el sufijo del mismo original. Se consideraron dos vías, densidad armónica de destinos con dominación de fibras y sufijo por original con control del sobrepaso. La primera queda detenida en su presupuesto de fibras. La segunda pasó la prueba en papel.
- **Amarillo y azul.** Se conserva el horizonte de paso \(H_x\), la cota de defecto estrictamente por debajo de 1 en el límite y la comparación con \(r_x\). Verificación aritmética puntual mediante fracciones exactas de \(3^5<2^8\), \(\alpha^3-3/320<1\) y \((1046/100)\alpha^3(7/10)<8(19/20)\). Sin barridos, recompilación, publicación ni otros hilos. F5 tiene SHA-256 `e9b73cfa2f7cdf992793e4181b3a15b59bf863e7481893bcfaad63302bea8e4d`.
- **Próxima obligación.** Probar la caja para el residual real. Puede actualizarse el dictamen con una cota que la implique o con un falsador del nuevo paso empleado para acotarla. Siguen abiertos la densidad uno de llegada a 1 y el objetivo global. Se mantienen `NO_DENSITY_THEOREM`, `NO_RHO_CERTIFICATE`, `NO_ALMOST_ALL` y `NO_GLOBAL_COLLATZ_CLAIM` en el sentido del objetivo de F5.
