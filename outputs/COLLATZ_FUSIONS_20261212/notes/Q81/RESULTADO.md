# Q81 · descenso y complemento de la salida inmediata 1

## Dominio histórico

Se fija $t=1007683442+2^{31}k$, con $k\ge0$, la semilla $N(t)$ del cilindro Q81 y el pivote $Q$ del mismo historial. Desde el corte sellado de 67 retornos la palabra es $1^5(2,1,2,2,1)(1,1,1,4,3,1)1^5(2,1)$. El libro de $Q$ es $(77,119,45397844462690795803689291191222963539)$. El de $Y=T^{90}(N)$ es $(90,138,78165352488271062445347782815864942240228457)$. El certificado usa los mismos $N$ y $Q$ para comparar todos los cortes.

Las fórmulas del cilindro son

\[
\begin{aligned}
N&=327011973360042097969616925075523440725119+2^{139}k,\\
Y&=8191004745446370118465320675987022843267877+2\cdot3^{90}k.
\end{aligned}
\]

Se tiene $8N\le Q<9N$, $25N<Y<101N/4$, $Q\equiv2\pmod{27}$ y $Y\equiv20\pmod{27}$.

## Descenso solicitado

Para $k=2048h$ se certifica la palabra física $(4,1,1,5)$ desde $Y$. Su libro es $(4,11,331)$ y el absoluto es

\[
(94,149,6446730218123606624633300451026413566122247481).
\]

El margen $N-T^{94}(N)=3051336455180779807658441308458572412278+13317594675750468063879577774265307296031886h$ es estrictamente positivo para todo $h\ge0$. Lean construye el segmento físico a partir de sus extremos impares y del libro exacto, y compone el historial sellado desde la misma semilla. [Módulo histórico](../../lean/Q81R5Historical.lean) · Recibo

## Partición física de la primera salida

La pendiente de $Y$ es dos veces una unidad módulo potencias de dos. Resolver la congruencia exacta de $3Y+1$ da la siguiente partición disjunta.

| Primera valoración $a$ | Parámetro $k$ | Progreso demostrado |
|---|---|---|
| 1 | $1\pmod2$ | Las continuaciones $(1,b)$ con $b\ge6$ y $(1,b,c)$ con $b+c\ge7$ dan pago o rango menor. Quedan los frentes $(1,b,c)$ con $b+c\le6$. |
| 2 | $2\pmod4$ | Seis doses iniciales cuando $k\equiv2622\pmod{4096}$ activan un consumidor de pago o rango menor. Quedan bancos cortos impagados. |
| 3 | $4\pmod8$ | El clasificador Lean deja las tres fronteras débiles $(3,1,1)$, $(3,1,2)$ y $(3,2,1)$. |
| 4 | $0\pmod{16}$ | El primer corte activa el consumidor de fase 1 bajo el pivote $Q$. |
| 5 | $8\pmod{32}$ | El primer corte cae bajo $3N$ y $Q$. El consumidor devuelve pago, A2 o frontera certificada bajo $Q$. |
| 6 | $56\pmod{64}$ | Entrada A2 y una captura mixta adicional. |
| ≥7 | $24\pmod{64}$ | Descenso directo respecto al mismo $N$. |

Para $a=4$, el corte $A=(3Y+1)/16$ tiene fase $1\bmod3$ y satisface $16A<81N+25$ y $3A+1<2Q$. Se aplica `Q81GrowingOneDecision.finish_phase_one_bank` a su libro absoluto. El consumidor agota los doses físicos y devuelve pago o reentrada estricta. Esto cubre las colas débiles de $(4,1,1,b)$ por un corte anterior. La clasificación posterior por $b$ también da descenso para todo $b\ge5$, A2 para $b=4$ y B8 para $b=3$. En esa continuación $k\equiv0\pmod{64}$, y $b=5$ exactamente cuando $k\equiv0\pmod{2048}$.

Tras seis doses, el libro local es $(6,12,3367)$. Su corte tiene fase $1\bmod3$ y las mismas dos guardas para el consumidor. Esto corresponde a $Y\equiv1\pmod{8192}$, que da la clase $k\equiv2622\pmod{4096}$. No exige que el séptimo retorno sea de una valoración elegida.

[Consumidor de las salidas fuertes y de seis doses](../../lean/Q81R5Complement.lean) · Recibo

La integración Lean parte de la primera arista física para cada $k$. Consume toda la clase $k\equiv0\pmod8$, la clase de seis doses, las salidas fuertes tras el primer 1 y todos los casos certificados del primer 3. En los estados pendientes conserva las aristas que ya observó y el libro absoluto del último corte. Los resultados de pago o reentrada usan siempre el rango respecto al $Q$ histórico. [Partición integrada](../../lean/Q81R5Partition.lean) · Recibo

## Captura mixta de la salida 6

Para toda semilla que realiza $a=6$, se toma su siguiente valoración física $b\ge1$. El original ejecuta $(6,b)$ desde $Y$, mientras la fuente

\[
w=213066830750827693982332174267406172623743+
454068723960870676427007621754009490230272\,k<N
\]

alcanza el mismo terminal por $(1^6,3,1,2,1,b+2)$. Lean certifica los libros $(92,144+b,726834265024151308109425250409463233613629361)$ y $(11,15+b,210299)$. Se obtienen de $512Y=3^9w+19555$ y $2^{6+b}T=9Y+67$, con extremos positivos impares. Para $k=120\pmod{128}$ la ruptura posterior es $b=1$ y $T>N$, de modo que la fuente menor aporta el pago. La convergencia se deduce sólo bajo la hipótesis inductiva para esa fuente. [Certificado de captura](../../lean/Q81R5Historical.lean)

## Fronteras y decisión

Las tres fronteras de $a=3$ se realizan en $k\equiv12\pmod{32},28\pmod{64},4\pmod{64}$, con libros locales $(3,5,49),(3,6,49),(3,6,65)$. Superan $9N$. La última también recupera la fase de $Y$ con altura menor que $Y$. Para iterar ese progreso hace falta un dominio que admita ese nuevo corte y respete su precio. El clasificador Lean agota el primer 3 hasta estos tres bordes y conserva sus aristas reales y el libro absoluto. [Certificado de la salida 3](../../lean/Q81R5FirstThree.lean) · Recibo

En $a=1$, la fuente pagada llega primero a $P$ con $Y=9P+2$. Si $P$ da un retorno de valoración $d\ge2$ hasta $U$, el mismo cofactor determina la racha maximal de $d-2$ unos tras la primera arista 1 del original. La ruptura $\beta$ lleva a $Z$ con $2^{\beta-1}Z=3^{d+1}U-1$. El aditivo negativo excluye una palabra física desde $U$ que iguale uniformemente esa pendiente. Un retorno después, el aditivo requerido sería $2^{\beta-1}-3$. Si alcanza el mínimo físico correspondiente, ya hay descenso bajo $N$ en $Z$. La comprobación dirigida $k=1$ realiza $d=3$, ruptura 3 y retorno siguiente 2, con ambos cortes sobre $N$. Este obstáculo sólo afecta al transporte uniforme desde ese corte con sus relojes fijados. La primera obligación pendiente es pagar esta continuación con una fuente distinta o un conector posterior.

Como contraste de precio, la inversión exacta en el propio $Y$ excluye fuentes pagadas de hasta 16 retornos. Para $d\le16$ retornos, el libro y $Y>25N$ fuerzan $24\cdot2^D<3^d$ sobre las divisiones $D$. La inversión se agota dentro de esos topes usando la fase constante $Y\equiv9068942\pmod{3^{16}}$ del cilindro. La exclusión se refiere a ese terminal y horizonte.

El cambio de De Bono fue separar el pago final del primer corte válido. Un conector largo certifica el descenso solicitado, mientras el consumidor de fase 1 admite gran parte del complemento de la salida 4 desde un corte anterior. En paralelo se reutilizaron los libros de la fuente para cambiar el terminal de la salida 6 y se contrastó la obstrucción en la salida 1. Los encargos de historia, consumos de rango, captura y revisión se mantuvieron separados.

NO_DENSITY_THEOREM · NO_RHO_CERTIFICATE · NO_ALMOST_ALL · NO_GLOBAL_COLLATZ_CLAIM
