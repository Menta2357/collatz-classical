# Base0 · Transferencia para ν₃(x+1) = 2 en x ≡ 2 módulo 32

## Resultado condicional

El lema `CollatzResidualBase0T11.exact_reserve_two` demuestra bajo el nuevo Remaining0 la transferencia P(x) para todo x ≡ 2 módulo 32 con 9 ∣ x+1 y 27 ∤ x+1. Aquí P(x) significa que si X(x) = 3x+2 llega a 1, entonces Y(x) = 27x+20 también llega a 1.

Para u = 508 + 768t esta regla permite retirar t ≡ 11 o 20 módulo 27, salvo t ≡ 741 módulo 1024. La primera instancia es u = 8956. La exclusión es disjunta de las anteriores por `disjoint` y cubre 2046 de cada 27648 parámetros t. Este recuento no establece densidad orbital.

El teorema `CollatzResidualBase0T11.convergence_iff_remaining` mantiene la equivalencia entre convergencia universal y la conjunción del nuevo Remaining0 con `CollatzResidualP2H0.Remaining65`. Ambas obligaciones siguen abiertas.

## Cambio de índice

Las congruencias x ≡ 2 módulo 32 y 9 ∣ x+1 equivalen a x = 98 + 288p. El corte b = (x−2)/4 = 24 + 72p es múltiplo de ocho y de rango 1. La reducción de dos potencias de tres de TernaryReduction.reserveDrop sugiere el segundo índice v = 8(x+1)/9 − 1 = 87 + 256p, de rango 0. El primer fallo potencial es 3 ∣ v+1. El lema `obstruction` lo hace equivalente a 27 ∣ x+1 y así precisa el límite de esta regla. Para la reserva exacta 2, b y v son admisibles. Ambos están fuera del soporte retirado, que tiene resto 4 módulo 8.

Cada paso E divide un par por dos. Cada paso O envía un impar z a (3z+1)/2. En cada fila se verifica 2^k F^k(z) = 3^o z + B.

| Recorrido | Palabra | k | o | B |
|---|---|---:|---:|---:|
| X(x) → X(b) | EE | 2 | 0 | 0 |
| X(v) → Y(b) | OOOEO | 5 | 4 | 73 |
| Y(v) → Y(x) | OEO | 3 | 2 | 7 |

Escribiendo C para la llegada a 1, de C(X(x)) se obtiene C(X(b)), luego C(Y(b)), C(X(v)), C(Y(v)) y C(Y(x)). Las dos transferencias se deducen del residual reducido. La demostración no presupone la convergencia de todos los menores.

## Aplicación al origen

Para t = 2 + 9q y x = c(t) = 2778402 + 4194304t tenemos p = 38774 + 131072q. La condición 27 ∤ x+1 equivale a q ≢ 0 módulo 3. La condición diádica t ≢ 741 módulo 1024 sólo interviene al regresar al índice u. Se reutilizan las rutas start, between, left, right y finish de CollatzResidualBase0W768 para concluir en el mismo Y(u) conservando todos los relojes y aditivos.

## Verificación

Lean 4.21 y reimportación independiente de quince declaraciones con axiomas estándar. Véase RECIBO.txt. El control check.py propaga y revierte los dos coeficientes afines de cada recorrido y verifica paridades y costes en cada paso. Se conservaron los objetos padre. La siguiente excepción ternaria de esta cadena empieza en t=14. La excepción diádica permanece abierta.
