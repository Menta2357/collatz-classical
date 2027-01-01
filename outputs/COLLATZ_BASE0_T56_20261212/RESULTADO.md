# Base0 · Dos cambios de índice para reserva ternaria cuatro

## Resultado condicional

Para u = 508 + 768t se retiran t ≡ 56,137 módulo 243 salvo t ≡ 741 módulo 1024. El primer u es 43516. Por disjoint la nueva familia es disjunta de las anteriores. Son 2046 restos por cada periodo de 243 × 1024 parámetros t. Este recuento no establece densidad orbital.

El teorema CollatzResidualBase0T56.remaining_iff prueba la equivalencia del anterior Remaining0 de T50 y el actual sin premisas adicionales. convergence_iff_remaining conserva la equivalencia de la convergencia universal con el nuevo Remaining0 y el mismo CollatzResidualP2H0.Remaining65. Ambos siguen abiertos.

## Cambio de índice

Sean X(x) = 3x+2, Y(x) = 27x+20, C la llegada a 1 y P(x) la implicación de C(X(x)) a C(Y(x)). El lema exact_reserve_four obtiene P(x) de Remaining0 cuando x ≡ 2 módulo 32, 81 divide x+1 y 243 no divide x+1. El primer cambio de índice dejaría un múltiplo de 9 al sumar uno. Se combinan los dos cambios en un único enlace físico.

Escribimos x = 1538 + 2592p, b = 384 + 648p y v = 1215 + 2048p, de modo que 4b+2 = x y 81(v+1) = 64(x+1). Ambos auxiliares tienen rango bajo y son admisibles fuera de Removed. En efecto b ≡ 0 y v ≡ 7 módulo 8 mientras todo índice retirado es 4 módulo 8. La condición ternaria de v equivale exactamente a la exclusión de 243 por obstruction.

| Recorrido | Palabra | k | o | B |
|---|---|---:|---:|---:|
| X(x) → X(b) | EE | 2 | 0 | 0 |
| X(v) → Y(b) | OOOOOOEE | 8 | 6 | 665 |
| Y(v) → Y(x) | OEOOEO | 6 | 4 | 119 |

De C(X(x)) se obtiene C(X(b)), luego C(Y(b)) por P(b), luego C(X(v)) por el segundo recorrido, y por P(v) se llega a C(Y(v)) y a C(Y(x)). Los recorridos están separados de las implicaciones lógicas.

## Aplicación al índice original

Con t = 56+81q y x = c(t) = 2778402+4194304t, p = 91689+131072q. La condición ternaria se cumple exactamente para q ≢ 2 módulo 3. En q = 2 la palabra sigue siendo física pero v deja de ser admisible por divisibilidad de v+1 por 3.

Se conservan las cinco rutas de CollatzResidualBase0W768, con i = 2034+3072t, j = 1287+1944t y K = 39116+59049t. Los índices i y j están fuera del soporte retirado. La excepción diádica interviene en la admisión de j.

Cada paso E divide un par por dos. Cada paso O envía un impar z a (3z+1)/2. En cada fila se verifica 2^k F^k(z) = 3^o z + B.

| Recorrido | Palabra | k | o | B |
|---|---|---:|---:|---:|
| X(i) → X(u) | EE | 2 | 0 | 0 |
| Y(i) → X(j) | EOEEOEE | 7 | 2 | 22 |
| Y(j) → K | OEO | 3 | 2 | 7 |
| X(c) → K | EEEOEEOEOOEOEOEOEEOOEE | 22 | 9 | 2496200 |
| Y(c) → Y(u) | EOEEEEEEEEEEEE | 14 | 1 | 2 |

Las transferencias en i y j proceden del nuevo Remaining0. La transferencia en c se obtiene por el enlace anterior. Los cinco recorridos reconstruyen P(u) con su Y original. No se presupone que todo natural menor converja.

## Evidencia y límites

Lean 4.21 y reimportación independiente de quince declaraciones con axiomas estándar. El control check.py verifica en ambos sentidos las tres rutas afines nuevas y sus costes, con paridad fija en cada paso. RECIBO.txt recoge las firmas auditadas y las huellas. Se reutilizan las rutas originales de W768 y se conserva el objeto padre T50. Siguiente fallo ternario en t=68. La excepción diádica sigue abierta.
