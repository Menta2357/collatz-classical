# Base0 y Base65 · Transferencia cruzada para t ≡ 29 módulo 729

## Resultado condicional

Para u = 508 + 768t se retira t = 29 + 729q salvo t ≡ 741 módulo 1024. La primera instancia tiene u = 22780. El lema `disjoint` prueba que la familia es disjunta de las exclusiones anteriores. El recuento en un período común es 1023 de cada 746496 parámetros t. Este recuento no establece densidad orbital.

El teorema `CollatzResidualBase0T29.convergence_iff_remaining` mantiene la equivalencia entre convergencia universal y la conjunción del nuevo Remaining0 con `CollatzResidualP2H0.Remaining65`. Ambas obligaciones siguen abiertas. En esta extensión, la equivalencia entre el residual anterior de Base0 y el nuevo requiere explícitamente Remaining65.

## Cambio de dominio

Escribimos C para la llegada a 1 y P(x) para la implicación de C(X(x)) a C(Y(x)), con X(x) = 3x+2 e Y(x) = 27x+20. Sean p = 431990 + 10616832q y c = 2778402 + 4194304t = 98 + 288p. Las rutas de T11 llevan a dos auxiliares.

* b = (c−2)/4 = 31103304 + 764411904q tiene rango 1 y es múltiplo de 24. Es admisible en el Remaining0 reducido y exterior a los índices retirados.
* v = 8(c+1)/9 − 1 = 110589527 + 2717908992q cumple 3 ∣ v+1. Por tanto falla la admisión en Base0. En cambio, v ≡ 7 módulo 16 y v ≡ 65 módulo 81.

El lema `from65` demuestra para cualquier índice de estas dos últimas clases que cumple LowRank y Eligible65 y evita cada exclusión de Remaining65. Los índices pares quedan descartados por paridad. Los productores impares excluidos proceden de una semilla de resto 15 módulo 16. Así se aplica Remaining65 directamente. No se usa LowResidual0 completo para recuperar el auxiliar, lo que evita una dependencia circular. El lema `cross` admite todo p cuyo v cumpla la condición ternaria.

## Historial y costes

Cada paso E divide un par por dos. Cada paso O envía un impar z a (3z+1)/2. En cada fila se verifica 2^k F^k(z) = 3^o z + B. Se reutilizan las tres rutas físicas de CollatzResidualBase0T11 sin usar su condición de reserva exacta 2, que aquí falla porque 27 ∣ c+1.

| Recorrido | Palabra | k | o | B |
|---|---|---:|---:|---:|
| X(c) → X(b) | EE | 2 | 0 | 0 |
| X(v) → Y(b) | OOOEO | 5 | 4 | 73 |
| Y(v) → Y(c) | OEO | 3 | 2 | 7 |

Desde C(X(c)) se deduce C(X(b)), luego C(Y(b)), C(X(v)), C(Y(v)) y C(Y(c)). Las transferencias lógicas se aplican por separado en b y v. Las rutas start, between, left, right y finish de CollatzResidualBase0W768 regresan al mismo Y(u) conservando todos los relojes y aditivos. La excepción diádica interviene en la admisión del auxiliar j del historial original.

## Verificación y alcance

Lean 4.21 y reimportación independiente de doce declaraciones con axiomas estándar. Véase RECIBO.txt. El control check.py propaga y revierte los dos coeficientes afines de cada recorrido y verifica paridades y costes en cada paso. Se conservaron los objetos padre. La siguiente excepción ternaria de esta cadena empieza en t=50. La excepción diádica sigue abierta.
