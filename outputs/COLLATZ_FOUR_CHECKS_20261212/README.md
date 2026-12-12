# Cuatro contrastes aritméticos y el límite de la familia 956

Resultados en papel con controles exactos. La [equivalencia formal de Base65](../COLLATZ_BASE65_956_20261212) es independiente de estas notas. Ninguno de estos contrastes elimina otra obligación global.

Ejecutar `python3 -IB check.py` desde esta carpeta. El programa comprueba las identidades finitas y las pendientes de las palabras afines. Los supuestos asintóticos del último apartado se declaran de forma explícita.

Usamos el mapa abreviado $F$ con paso E de $x$ a $x/2$ si es par y O de $x$ a $(3x+1)/2$ si es impar. El libro $(k,o,B)$ significa $2^k F^k(x)=3^o x+B$. Para índices $i$, escribimos $X(i)=3i+2$, $Y(i)=27i+20$ y $C(x)$ para la llegada a 1.

## Límite del selector de rango uno

En $s=4m$, $a=308+1296m$ y $v=411+1728m$, los recorridos EO y OOEE desde $X(a)$ y $X(v)$ se unen en $695+2916m$. Desde $Y(a)$, EEEE da $521+2187m$. Desde $Y(v)$, OEEOEO da $4691+19683m$. La discrepancia afecta sólo a estos terminales de 4 y 6 pasos.

## 1. D2-615 · antecedente pendiente

Para $r$ natural, $W=218651+839808r$, $U=(2^{3287}W-61)/81$ e $i=13665+52488r$, la palabra OOEO desde W llega a $Y(i)$ con libro $(4,3,23)$. El menor exponente $b$ que hace $2^b X(i)$ congruente con 20 módulo 27 es 12. Así $Y(v)=2^{12}X(i)$ para $v=6219396+23887872r$ y $0<i<v<U$.

Suponiendo disponibles las transferencias en $i$ y $v$, bastaría obtener $C(X(v))$. Se pasaría a $C(Y(v))$, luego a $C(X(i))$ por doce mitades físicas y finalmente a $C(Y(i))$. El problema es justificar el primer antecedente.

Consideremos un enlace uniforme con un brazo de pendiente $2^{3272-7n}3^{20+4n}$, para $0≤n≤466$. Como la pendiente de $X(v)$ es $2^{15}3^7$, la igualdad de las pendientes finales exigiría al menos $13+4n$ impares desde $X(v)$. Los primeros 15 pasos son EOOOEOEOEOEOOEO, con libro $(15,9,106774)$ y terminal $11207558+43046721r$. La pendiente ya es impar, así que el siguiente paso depende de r. La comparación excluye una sola palabra uniforme para ese enlace. La transferencia universal de resto 1 sigue abierta.

## 2. Escape · recuperación del cofactor después de dos transiciones

En este apartado cada símbolo numérico es la valoración de $3x+1$ en el retorno entre impares. Para $A=(1,2,2,1)$, $B=(1,2)$, AB significa primero A y luego B. Se obtiene $512W'=729W+1229$. Definimos $Q=17W+101$, $k=⌊(ν₂(Q)-1)/6⌋$ y $P=Q/64^k$. Por sustitución $512Q'=729Q-1024$.

Cuando dos AB físicos tienen reservas sucesivas $1,1,2$, se deducen

$$
512P_1=729P_0-16,\qquad 32768P_2=729P_1-16,\qquad
2^{24}P_2=531441P_0-19856.
$$

Como $531441<2^{20}$, se tiene $16P_2<P_0$. Con $N=8187412831654847$ y prefijo $(1,1,1,1,1,2,1,2,1,2,1,2,1,4)$ se alcanzan estos cortes.

| Corte | Estado impar | Cofactor P |
|---|---:|---:|
| $W_0$ | 18673010713580779 | 4960018470794896 |
| $W_1$ | 26587157832422635 | 7062213799237264 |
| $W_2$ | 37855543085617387 | 157115291126830 |

El libro absoluto de $N$ a $W_2$ registra 26 retornos, 39 divisiones y aditivo 6355666109993. El cofactor aumenta en la primera transición. Los 34 retornos posteriores a N, incluidos los dos bloques A siguientes, siguen por encima de N. Queda abierta la activación del conector para otras salidas.

## 3. Terras · rachas unitarias

Para un primer cruce físico, sea $d_t$ el número de pasos O antes de $t$ y $ρ_t=3^{d_t}/2^t$. Se cumple $ρ_t≥1$ antes del cruce $k$, y $ρ_k<1$. Escribimos $d=d_k$. El último paso es E, así que $k$ es la longitud binaria de $3^d$. Agrupando el aditivo normalizado por las 92 rachas impares, con inicio $t_i$ y longitud $ℓ_i$, se obtiene

$$
B/3^d=\sum_i (1-(2/3)^{ℓ_i})/ρ_{t_i} < 92-2r_1/3,
$$

donde $r_1$ cuenta las rachas de longitud uno. Cada una aporta a lo sumo un tercio y cada racha más larga aporta menos de uno. Si todas fueran unitarias, la desigualdad sería estricta desde el segundo inicio. Para $N≥H$ basta $3H(2^k-3^d)>(276-2r_1)3^d$.

Con $d=2301$, $k=3647$ y $H=100000$, este criterio basta con cinco rachas unitarias y falla con cuatro. Que falle el criterio deja el descenso sin decidir por esta vía. Los originales menores que H se rigen por el [control de pequeños en Lean](../COLLATZ_TERRAS92_SMALL_CLOCK_20261212). El descuento es una especialización del comparador por rachas de [Elias De Jesús, Realizer Bounds, proposición 1 y teorema 8](https://hexagonmath.org/pdf/2611.00459v3). El caso numérico se halla dentro de su cota general por número de impares. No se reivindica una mejora de esa cota.

## 4. Peso de los originales · lema condicional de sufijo corto

Fijemos $K=⌈(\log X)^{7/2}⌉$, $L=\log_2K$ y $H=⌊17L/16⌋$. En cada banda de masa inicial $m_ℓ$, cada original N pesa $1/(NZ_1(X))$. Consideramos productos de dos masas de preimágenes distintas divididos por $m_ℓ$ para un primer encuentro, cuando ambas historias ya han visitado $[1,K]$. Sea $P$ su suma y $P_{largo}$ la suma restringida a parejas cuyos dos sufijos desde la primera visita tardan más de H en llegar a 1, con el mismo denominador.

El siguiente cálculo presupone bandas disjuntas en número $O(\log X)$, $Z_1(X)$ acotado inferiormente por una constante positiva y una primera visita en $K/2<v≤K$. Para cada v se suponen a lo sumo seis relojes de entrada por banda. Esto ocurre si el tiempo total de la trayectoria desde el segundo destino es $8ℓ+1+d$ con $0≤d≤5$, pues el tiempo restante desde v es único. Se requiere además, uniformemente, que la masa de cada grupo fijado por banda, reloj y v sea

$$
O\big((\log X)/K+X^{-67/80}/Z_1(X)\big).
$$

Si la llegada desde v ocurre en $a≤H$ pasos con b impares, $2^a≥3^b v$ implica $b≤L/24+2/3$. Cada palabra determina a lo sumo un v. Aplicar el binomio con peso $1/16$ acota el número de valores de v por

$$
(H+1)16^{L/24+2/3}(17/16)^H=O(K^{9/32}),
$$

pues $\log_2(17/16)≤3/32$ y $1/6+51/512<9/32$. Para cada original corto la masa de parejas potenciales es a lo sumo $m_ℓ$ antes de dividir por esa cantidad. Cada pareja contribuye en un solo primer encuentro. Resulta $0≤P-P_{largo}=O((\log X)^{-33/64})$ bajo las hipótesis anteriores. Sigue pendiente $P_{largo}=O((\log X)^{-1/2})$ y el tratamiento de los plazos.

En el contraste de plazo, los originales 1579993 y 3159949 entran en $[1,83320]$ al paso 9 en 83320 y 55546. Sus respectivos sufijos tardan 164 y 165 pasos en llegar a 1, frente a plazos de 136 y 128. Una visita baja por sí sola puede exceder el plazo. El control finito no certifica las hipótesis de masa ni implica un resultado de densidad.
