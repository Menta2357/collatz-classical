# Base0 y Base65 · Acceso directo para t ≡ 50 módulo 81

## Resultado condicional

Para u = 508 + 768t se retira t = 50 + 81q salvo t ≡ 741 módulo 1024. La primera instancia tiene u = 38908. La exclusión es disjunta de las anteriores por `disjoint` y cubre 1023 de cada 82944 parámetros t. Este recuento no establece densidad orbital.

El teorema `CollatzResidualBase0T50.convergence_iff_remaining` mantiene la equivalencia entre convergencia universal y la conjunción del nuevo Remaining0 con `CollatzResidualP2H0.Remaining65`. Ambas obligaciones siguen abiertas. La equivalencia entre los dos Remaining0 requiere explícitamente Remaining65.

## Cambio de dominio

Escribimos C para la llegada a 1 y P(x) para la implicación de C(X(x)) a C(Y(x)), con X(x) = 3x+2 e Y(x) = 27x+20. El auxiliar c(t) = 2778402 + 4194304t cumple c(t) ≡ 65 módulo 81 exactamente cuando t ≡ 50 módulo 81, como demuestra `phase_iff`. En este caso c(t) = 212493602 + 339738624q y tiene resto 2 módulo 8, por lo que su rango es 2. Aunque 3 divide c(t)+1, la transferencia en c(t) se obtiene directamente de Remaining65.

El lema `from65` se aplica a todo x de rango bajo con resto 65 módulo 81, x no divisible por 4 y x ≢ 15 módulo 16. Comprueba Eligible65 y cada exclusión de Remaining65. Los índices pares excluidos son múltiplos de cuatro y los impares excluidos proceden de una semilla de resto 15 módulo 16. El lema `direct` aplica este criterio a los índices de resto 2 módulo 8 y 65 módulo 81. El lema `auxiliary` no necesita ninguna premisa de Base0. Esto evita depender de la misma transferencia que se quiere retirar.

## Historial y costes

Se conservan las cinco rutas de CollatzResidualBase0W768, con i = 2034+3072t, j = 1287+1944t y K = 39116+59049t. Los índices i y j están fuera del soporte retirado. La excepción diádica interviene en la admisión de j.

Cada paso E divide un par por dos. Cada paso O envía un impar z a (3z+1)/2. En cada fila se verifica 2^k F^k(z) = 3^o z + B.

| Recorrido | Palabra | k | o | B |
|---|---|---:|---:|---:|
| X(i) → X(u) | EE | 2 | 0 | 0 |
| Y(i) → X(j) | EOEEOEE | 7 | 2 | 22 |
| Y(j) → K | OEO | 3 | 2 | 7 |
| X(c) → K | EEEOEEOEOOEOEOEOEEOOEE | 22 | 9 | 2496200 |
| Y(c) → Y(u) | EOEEEEEEEEEEEE | 14 | 1 | 2 |

De C(X(u)) se obtiene C(X(i)), C(Y(i)), C(X(j)), C(Y(j)), C(K), C(X(c)), C(Y(c)) y finalmente C(Y(u)). Las dos primeras transferencias lógicas se deducen del nuevo Remaining0 y la tercera del mismo Remaining65. No se presupone que todo natural menor converja.

## Verificación y límites

Lean 4.21 y reimportación independiente de trece declaraciones con axiomas estándar. Véase RECIBO.txt. El control check.py comprueba la sustitución afín y los cinco libros. Las paridades de cada prefijo están certificadas en los lemas originales de W768. Se conservaron los objetos padre. La siguiente excepción ternaria de esta cadena empieza en t=56. La excepción diádica sigue abierta.
