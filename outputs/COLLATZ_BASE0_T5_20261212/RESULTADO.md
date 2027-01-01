# Base0 · Segundo enlace ternario para u = 508 + 768t

## Resultado

Se retiran de Remaining0 las progresiones t ≡ 5, 86 módulo 243 con t ≢ 741 módulo 1024. La primera contiene u = 4348. En esta familia hay dos clases de t por cada 243 y la condición diádica conserva 1023 de 1024 refinamientos en cada clase. Es un recuento de parámetros. No implica una densidad orbital.

El teorema `CollatzResidualBase0T5.convergence_iff_remaining` mantiene la equivalencia entre convergencia universal y la conjunción del nuevo Remaining0 con `CollatzResidualP2H0.Remaining65`. Ambos siguen abiertos. La demostración de la transferencia requiere el residual reducido. No se presupone que todo natural menor converja.

## Cambio de enlace

Se toma t = 5 + 81q, con q natural. La transferencia en c = 2778402 + 4194304t falla como aplicación directa de Eligible0 porque 3 divide c+1. Como c ≡ 74 módulo 81, la construcción de TernaryFamilies.X11 e Y11 sugiere el auxiliar v = 1888 + 2048((c−74)/81). Se han certificado las rutas directamente. Se mantiene el corte b = (c−2)/4. La primera falsación posible es que v salga del dominio admisible. El lema obstruction da 3 ∣ v+1 exactamente cuando q ≡ 2 módulo 3. Esos parámetros quedan fuera de esta regla.

Las etiquetas son X(x) = 3x+2 e Y(x) = 27x+20. F divide por dos los pares y lleva un impar a (3x+1)/2. Cada palabra contiene E en los pasos pares y O en los impares, con 2^k F^k(x) = 3^o x + B.

| Recorrido | Palabra | k | o | B |
|---|---|---:|---:|---:|
| X(c) → X(b) | EE | 2 | 0 | 0 |
| X(v) → Y(b) | EOEOEEOEEOOEO | 13 | 6 | 14638 |
| Y(v) → Y(c) | EEOEEOEEOEO | 11 | 4 | 2188 |

b = 5937480 + 84934656q y v = 600491872 + 8589934592q son múltiplos de ocho y de rango 1. Los índices retirados son 4 módulo 8. Queda así justificado obtener las dos transferencias del residual reducido, sin invocar la que se intenta demostrar. De C(X(c)) se deduce C(X(b)), luego C(Y(b)), C(X(v)), C(Y(v)) y C(Y(c)). Los dos usos de transferencia son implicaciones lógicas. Se reutilizan las rutas start, between, left, right y finish de CollatzResidualBase0W768 para volver a Y(u) con el historial original y cada reloj por separado.

## Verificación y límites

Lean 4.21 y reimportación independiente de trece declaraciones. Véase RECIBO.txt. El control check.py propaga y revierte los dos coeficientes afines de cada recorrido y verifica paridades y costes en cada paso. Se conservaron los objetos padre. La adición es disjunta de la exclusión anterior por el teorema disjoint. El siguiente t fuera de las reglas de esta cadena es 8. La excepción diádica sigue abierta.
