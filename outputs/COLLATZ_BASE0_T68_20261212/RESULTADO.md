# Base0 · La fase 29 permite retirar toda la clase t ≡ 68 módulo 81 salvo la excepción diádica

## Resultado condicional

Para u = 508 + 768t y t = 68 + 81q, basta t ≢ 741 módulo 1024. La primera instancia tiene u = 52732. El lema disjoint separa la familia de todas las anteriores. Son 1023 de cada 82944 valores del parámetro. La cuenta se refiere al dominio de las condiciones de la reducción.

CollatzResidualBase0T68.remaining_iff prueba que el Remaining0 de T56 equivale al nuevo Remaining0. El teorema convergence_iff_remaining conserva la equivalencia de la convergencia universal con el nuevo Remaining0 y el mismo CollatzResidualP2H0.Remaining65. Ambas obligaciones universales siguen abiertas.

## Admisión de la fase completa

Escribimos X(x) = 3x+2, Y(x) = 27x+20, C para la llegada a 1 y P(x) para la implicación de C(X(x)) a C(Y(x)). El auxiliar x = c(t) = 2778402 + 4194304t cumple x ≡ 2 módulo 32 y x ≡ 29 módulo 81. Como 3 divide x+1, la transferencia directa de Base0 falla. La primera fila sola también falla en h ≡ 2 módulo 3 por divisibilidad de v+1 por 3.

El lema phase29 cubre todos los x con esos dos restos bajo el nuevo Remaining0. Con x = 1730+2592p y b = 432+648p se tiene X(x) → X(b) mediante EE, libro (2,0,0). El paso de 9x+8 a Y(b) usa EO, libro (2,1,2). El índice b es de rango 1, múltiplo de 24 y exterior al soporte retirado. Así P(b) permite deducir C(9x+8) de C(X(x)).

Se reutiliza ElevenBridges29.coverage para seleccionar un par físico. Cada fila lleva X(v) a 9x+8 e Y(v) a Y(x). La tabla da el número común de pasos n y los pares de impares y aditivo de cada brazo. El código Lean conserva además ambas palabras literales y sus paridades.

| x | v | n | X, impares y aditivo | Y, impares y aditivo |
|---|---|---:|---|---|
| 29+81h, h ≢ 2 módulo 3 | 187+512h | 9 | 5, 919 | 4, 547 |
| 677+2187h | 31192618+100663296h | 25 | 7, 60818560 | 6, 48236494 |
| 1406+2187h | 64747050+100663296h | 25 | 7, 60818560 | 6, 48236494 |
| 2135+6561h | 1023973+3145728h | 20 | 8, 1902767 | 7, 1509623 |
| 6509+6561h | 3121125+3145728h | 20 | 8, 1902767 | 7, 1509623 |
| 4322+19683h | 22637770282+103079215104h | 35 | 9, 62283524224 | 8, 49411606078 |
| 10883+19683h | 56997508650+103079215104h | 35 | 9, 62283524224 | 8, 49411606078 |
| 17444+59049h | 3717331+12582912h | 22 | 10, 8352461 | 9, 8240801 |
| 56810+59049h | 12105939+12582912h | 22 | 10, 8352461 | 9, 8240801 |
| 37127+59049h | 15823279+25165824h | 23 | 10, 15228697 | 9, 12092293 |
| 191+729h | 807+3072h | 10 | 6, 2081 | 5, 1661 |
| 434+729h | 1831+3072h | 10 | 6, 2081 | 5, 1661 |

En la fila que toca, 3 no divide v+1. Los restos de v pertenecen a Shape, que garantiza rango bajo y excluye la guarda de vecinos y la reserva diádica prohibida. Todo índice retirado tiene resto 28 módulo 32 y ninguno de estos auxiliares tiene ese resto. El lema auxiliary obtiene P(v) directamente del residual reducido. La convergencia se transporta por los dos brazos para deducir P(x). En ningún punto se presupone que todo natural menor converge.

## Retorno al mismo índice original

En t = 68+81q se tiene p = 111107+131072q.

Se conservan las cinco rutas de CollatzResidualBase0W768, con i = 2034+3072t, j = 1287+1944t y K = 39116+59049t. Los índices i y j están fuera del soporte retirado. La excepción diádica interviene en la admisión de j.

Cada paso E divide un par por dos. Cada paso O envía un impar z a (3z+1)/2. En cada fila se verifica 2^k F^k(z) = 3^o z + B.

| Recorrido | Palabra | k | o | B |
|---|---|---:|---:|---:|
| X(i) → X(u) | EE | 2 | 0 | 0 |
| Y(i) → X(j) | EOEEOEE | 7 | 2 | 22 |
| Y(j) → K | OEO | 3 | 2 | 7 |
| X(c) → K | EEEOEEOEOOEOEOEOEEOOEE | 22 | 9 | 2496200 |
| Y(c) → Y(u) | EOEEEEEEEEEEEE | 14 | 1 | 2 |

Las transferencias en i y j proceden del nuevo Remaining0. La de c procede de phase29. Las implicaciones lógicas se mantienen separadas de las aristas físicas. Se obtiene P(u) con el Y original.

## Evidencia y límite

Lean 4.21 y reimportación independiente de 28 declaraciones con axiomas estándar. El control check.py verifica en ambos sentidos los 24 recorridos de los doce pares y los dos de entrada por propagación afín exacta. RECIBO.txt recoge las firmas auditadas y las huellas. Se reutilizan las rutas originales de W768 y se conservan los objetos padre. La próxima excepción ternaria empieza en t=110. La excepción diádica sigue abierta.
