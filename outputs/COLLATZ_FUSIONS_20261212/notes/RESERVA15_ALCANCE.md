# Base0 · Qué parte de la reserva 15 cambia

Revisión de Codex, madrugada del 12 de diciembre de 2026, hora de Madrid. La comparación de dominios que sigue es una derivación aritmética. La compilación de la transferencia y su integración corresponden a Nexo. Ninguna identidad de este informe presupone la conjetura.

## La familia y el testigo

Sean $w(t)=63484+73728t$, $X(i)=3i+2$, $Y(i)=27i+20$ y $P(i)$ la implicación entre la convergencia de $X(i)$ y la de $Y(i)$ en ese orden. En la fase $h=10$, $σ=3$ del productor histórico, se tiene

$$
d=(1884+2187t)/2^{10},\quad v=(3^8d-3)/4,\quad
v+1=(3^{15}t+3^8\cdot1884+1024)/2^{12}.
$$

La reserva 15 exacta exige que el numerador final sea congruente con $2^{27}$ módulo $2^{28}$. Como $3^{15}$ es impar, existe una sola clase. Su representante es $104451692$ y, al escribir $t=104451692+2^{28}r$, queda $d=223081887+2187\cdot2^{18}r$, de resto 3 módulo 4, y $v+1=2^{15}(11166689+28697814r)$. Esto comprueba también la fase y el orden requeridos.

El testigo $t=1178193516$ equivale a $r=4$. La construcción cubre $t=1178193516+2^{190}j$, es decir, $r=4+2^{162}j$, para todo $j$ natural. Es una progresión infinita. En esta parametrización precisa constituye una clase de $r$ módulo $2^{162}$. Esa medida se refiere al dominio de la construcción y no a la frecuencia de los recorridos de Collatz.

## Reproducción del encuentro

Los [ocho libros originales](../checks/libros.json) suman 422 aristas repartidas entre varios orígenes. Para cada arista se verificó que la pendiente es par antes de aplicar el paso y que la paridad del intercepto coincide con la letra. En cada prefijo se comprobó $2^k F^k(x)=3^o x+B$. Las pendientes coinciden también en cada destino. En particular,

$$
F^{147}(Y(I))=F^{178}(Y(v))=616907+3^{113}j.
$$

| Índice | Valor en el testigo | Rango | Residuo módulo 73728 |
|---|---:|---:|---:|
| $w$ | 86865851611132 | 1 | 63484 |
| $A$ | 13044590433214 | 6 | 13246 |
| $B$ | 79335367405908 | 1 | 69972 |
| $I$ | 20104440207273 | 0 | 6057 |
| $Q$ | 858903073791 | 0 | 37887 |

Los cuatro índices auxiliares están fuera del soporte de los originales históricos. Por eso la hipótesis `Outside` aporta $P(A),P(B),P(I),P(Q)$ sin pedir convergencia de todos los menores. El encuentro 147/178 conecta dos brazos intermedios. El objetivo sigue siendo $P(w)$ y el último tramo de vuelta utiliza $F^{13}(Y(w))=Y(Q)$. Los 422 pasos no forman una sola órbita.

## Por qué la clase estaba fuera de la cobertura anterior

Se cotejó la definición de [OrdersNoReserve](../lean/CollatzResidualBase0OrdersNoReserve.lean) siguiendo las uniones de [WholeQ](../lean/CollatzResidualBase0WholeQ.lean). La inyectividad de $w$ fija $t$ y la valoración de $B(t)+1$ fija $h$ y $d$. Para toda la nueva progresión se tiene lo siguiente.

- El original tiene rango 1 y satisface `Eligible0`. Los residuos de $w+1$ módulo 3 y 8192 son 2 y 6141. Con $w=4a$, $9a+1$ da 120 módulo 128. En la primera guarda vecina sólo cabe $k=1$ y $3c$ da 5 módulo 8, en vez de 1. La segunda guarda exige resto 1 módulo 4.
- En el pivote, $v$ da 3 módulo 4 y $8192$ divide $v+1$. Fallan las guardas vecinas, la de rango alto, el caso sin reserva y la de reserva 13 exacta. La excepción que requiere $(v+1)/8192$ de resto 319 módulo 512 recibe un múltiplo de cuatro. La otra excepción exige rango alto. La primera ruptura tabulada requiere un cociente impar, 1587 o 3453 módulo 8192.
- Reserve67 y Shadow32 fijan $t$ en 3788396 y 70897260 módulo $2^{28}$ respectivamente, frente a 104451692. Gap7 y las ramas de Alternative2, 6317, rango 14–18 y WholeQ exigen $t=37342828$ módulo $2^{27}$, también distinto.

La conclusión aritmética es que la familia añadida sí pertenecía a las obligaciones anteriores. Esto es independiente de la prueba de equivalencia por unión de conjuntos, que por sí sola admitiría solapamientos. La siguiente prueba de alcance estructural sería cubrir todos los $r$ de la fase indicada, o reducir el complemento mediante una regla repetible con hipótesis de inducción justificadas. Se conserva `Remaining65`.
