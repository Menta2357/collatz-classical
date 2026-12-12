# Base0 · Transferencia para todo el soporte histórico

Para todo t natural se obtiene la transferencia en w(t) = 63484 + 73728t bajo Outside. Escribimos X(u) = 3u+2, Y(u) = 27u+20, C(x) para la llegada a 1 y P(u) para la implicación C(X(u)) ⇒ C(Y(u)). El mapa abreviado F divide los pares por dos y lleva los impares a (3x+1)/2.

El contraste propuesto era el orden 9 exacto, t ≡ 108 (mod 1024). El cambio de enlace consiste en permitir tres transferencias fuera del soporte y comprobar las pendientes con t libre. Las cinco rutas funcionan para todo t ≥ 0. En particular se retiran los órdenes 0 a 9 que quedaban en ese soporte, sin volver a contar el caso t ≡ 620 (mod 1024).

## Índices y prueba

Se eligen i = 253938 + 294912t, j = 160695 + 186624t, c = 346711330 + 402653184t y K = 4881134 + 5668704t. Estos tres índices son **mayores** que w(t). Una inducción sobre índices menores no autorizaría las transferencias. Outside exige P en todos los índices admisibles de rango bajo que no sean 63484 módulo 73728. Aquí i y c valen 2 módulo 8 y j vale 7 módulo 16. Sus rangos son 2, 2 y 0 respectivamente en el orden i, c, j. Ninguno más uno es múltiplo de 3 o de 8192, y ninguno satisface NeighborGuard. Los tres están fuera del soporte por su resto módulo 4.

| Origen | Destino | Pasos | Impares | Aditivo |
|---|---|---:|---:|---:|
| X(i) | X(w) | 2 | 0 | 0 |
| Y(i) | X(j) | 7 | 2 | 22 |
| Y(j) | K | 3 | 2 | 7 |
| X(c) | K | 22 | 9 | 2496200 |
| Y(c) | Y(w) | 14 | 1 | 2 |

Cada fila certifica las paridades y la identidad 2^n F^n(x) = 3^o x + B. Los relojes son independientes. Partiendo de C(X(w)), la primera fila da C(X(i)). Aplicamos P(i) y la segunda fila para obtener C(X(j)). Ahora P(j) y la tercera fila dan C(K). La cuarta devuelve C(X(c)) y la última, tras P(c), da C(Y(w)). El extremo final es el Y original. Las implicaciones lógicas no se contabilizan como pasos de la órbita.

## Integración y alcance

En Lean, `CollatzResidualBase0WholeW.whole` usa únicamente Outside. `remaining_iff` aplica la separación de dominio de Base0Domain620 y descarga LowOrders. `convergence_iff_remaining` conserva la equivalencia con la convergencia universal, con Remaining0 definido ahora como Outside y con CollatzResidualP2H0.Remaining65 intacto.

La primera falsación sería una paridad dependiente de t, un coste distinto o un auxiliar no admisible. El verificador independiente `python3 -IB check.py` coteja las pendientes, cada prefijo y las inversas de los cinco recorridos. Lean y una importación separada certifican los resultados. No se afirma una densidad orbital, una mejora externa ni la conjetura. Siguen abiertas las transferencias exteriores y Remaining65. Para ampliar esta regla a otra familia habrá que preservar la independencia de los auxiliares al retirar el nuevo dominio.
