# Base0 · Regla uniforme para el productor histórico 620

Sea $X(u)=3u+2$, $Y(u)=27u+20$, y sea $C$ la llegada a 1 bajo el mapa abreviado. La transferencia en $u$ significa $C(X(u))\Rightarrow C(Y(u))$. Con $w(t)=63484+73728t$, la regla de los órdenes 10 a 12 dejaba dentro de $t\equiv620\pmod{1024}$ exactamente la clase $t=6764+8192z$, $z\ge0$. Escribimos $q=602+729z$. Entonces $1884+2187t=3\cdot8192q$ y el orden es $13+\nu_2(q)$.

## El enlace de entrada

El intento anterior con un auxiliar obtenido tras EO dejaba distancias 61 y 11 en los dos pares de relojes de pendientes compatibles. Se cambia el auxiliar por $i=62208q-2$. El corte $U=46656q-1$ tiene como preimagen por dos divisiones pares a $4U=X(i)$. Se elige el corte en el paso 20 para que la otra etiqueta $Y(i)$ coincida exactamente con el paso 9 de $X(c)$, donde $c=393216q-9$ es el auxiliar del retorno 25/16. Se mantiene $K=2\cdot3^{11}q-7$.

| Inicio | Destino | Pasos | Impares | Aditivo |
|---|---|---:|---:|---:|
| X(w(t)) | U | 20 | 9 | 641246 |
| X(i) | U | 2 | 0 | 0 |
| X(c) | Y(i) | 9 | 6 | 817 |
| Y(w(t)) | K | 25 | 12 | 174682840 |
| Y(c) | K | 16 | 7 | 28949 |

El libro desde cada inicio $x$ hasta $y$ satisface $2^n y=3^o x+B$. Los cinco recorridos fijan cada paridad. Se pueden reproducir mediante `python3 check.py`, sin dependencias externas.

## Admisión e inducción

Los dos índices son positivos y menores que $w(t)$. La hipótesis Outside pide transferencias para los índices de rango bajo admisibles fuera de 63484 módulo 73728. El índice $c$ es admisible de rango cero. En cambio, $i+2=2^8\cdot243q$ tiene rango sin cota. Como $i$ es admisible y vale 2 módulo 4, se aplica CollatzResidualBase0WholeQ.rank_route. Esta inducción usa la fase 2 módulo 4 y disminuye el rango hasta llegar a índices exteriores. No requiere que todos los auxiliares de la recursión sean menores que el origen ni que estén disponibles bajo una inducción local por tamaño.

A partir de $C(X(w(t)))$, el primer encuentro da $C(X(i))$. La transferencia en $i$ proporciona $C(Y(i))$, que por los nueve pasos de $X(c)$ da $C(X(c))$. La transferencia en $c$ y el encuentro en $K$ dan $C(Y(w(t)))$. Las transferencias lógicas no se cuentan como pasos orbitales.

## Alcance

La composición con CollatzResidualBase0OrdersComplete.full_transfer cubre el productor $t\equiv620\pmod{1024}$ bajo Outside. El residual nuevo recupera Outside porque toda exclusión de Base0 se encuentra en el soporte 63484 módulo 73728. Se conserva literalmente CollatzResidualP2H0.Remaining65. Quedan abiertas las dos obligaciones universales. No se infiere una densidad orbital ni una solución de Collatz.
