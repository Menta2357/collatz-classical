# Base0 · Tres enlaces cubren seis clases módulo 81

## Resultado condicional

Para u = 508 + 768t se retiran los restos 14, 23, 32, 41, 59 y 77 de t módulo 81, con la excepción t ≡ 741 módulo 1024. La primera instancia tiene u = 11260. La prueba `disjoint` separa la nueva familia de las retiradas antes. Por coprimalidad, se añaden 6138 de cada 82944 parámetros t. Este recuento no establece densidad orbital.

El teorema `CollatzResidualBase0T14.convergence_iff_remaining` mantiene la equivalencia entre convergencia universal y la conjunción del nuevo Remaining0 con `CollatzResidualP2H0.Remaining65`. Ambas obligaciones siguen abiertas.

## Admisión de los índices auxiliares

Se usa X(x) = 3x+2, Y(x) = 27x+20 y P(x) = C(X(x)) ⇒ C(Y(x)), donde C expresa llegada a 1. Para t = 5+9q se tiene 3 ∣ c+1, con c = 2778402 + 4194304t. El corte b = (c−2)/4 = 5937480 + 9437184q es múltiplo de ocho y de rango 1. Las filas de TernaryReduction para (c+1)/3 módulo 27 sugieren tres rutas. La primera dificultad es que el índice v0 también tiene resto 4 módulo 8, como los retirados.

El lema `support32` demuestra que **todos** los índices retirados tienen resto 28 módulo 32. El auxiliar v0 tiene resto 12. Para demostrar que tampoco satisface NeighborGuard, se escribe v0 = 4a. Entonces 9a+1 ≡ 4 módulo 8. La forma 2·4^k·d con 3^k·d ≡ 1 módulo 8 daría resto 2 para k = 0 y 0 para k positivo. La otra guarda exige un índice impar. El lema `auxiliary` combina esta exclusión con las de los otros dos auxiliares.

| Fase | Índice auxiliar | Resto módulo 32 | Rango | Falla 3 ∤ v+1 cuando |
|---|---|---:|---:|---|
| q = 3k+1 | v0 = 291549196 + 536870912k | 12 | 1 | k ≡ 2 módulo 3 |
| q = 3k+2 | v1 = 235253083 + 268435456k | 27 | 0 | k ≡ 1 módulo 3 |
| q = 3k | v2 = 1801475618 + 8589934592k | 2 | 2 | k ≡ 0 módulo 3 |

De ahí se exige q módulo 9 distinto de 0, 5 y 7. Esta condición basta para `indirect`. La excepción diádica interviene sólo al regresar a u. Un fallo de admisión por este método deja disponibles otras rutas.

## Historial y costes

Cada paso E divide un par por dos. Cada paso O envía un impar z a (3z+1)/2. En cada fila se verifica 2^k F^k(z) = 3^o z + B.

| Recorrido | Palabra | k | o | B |
|---|---|---:|---:|---:|
| X(c) → X(b) | EE | 2 | 0 | 0 |
| X(v0) → Y(b) | EOOEEOOEO | 9 | 5 | 1006 |
| Y(v0) → Y(c) | EEEOOEO | 7 | 3 | 184 |
| X(v1) → Y(b) | OOEEOOEO | 8 | 5 | 503 |
| Y(v1) → Y(c) | OEEOEO | 6 | 3 | 65 |
| X(v2) → Y(b) | EEEOEEOEEOOEO | 13 | 5 | 14152 |
| Y(v2) → Y(c) | EOEEEEEEOEO | 11 | 3 | 1810 |

Desde C(X(c)) se deduce C(X(b)), luego C(Y(b)), C(X(v)), C(Y(v)) y C(Y(c)). Las transferencias se deducen del residual reducido y se distinguen de los pasos físicos. Las rutas start, between, left, right y finish de CollatzResidualBase0W768 regresan al mismo Y(u) conservando todos los relojes y aditivos.

## Verificación

Lean 4.21 y reimportación independiente de dieciocho declaraciones con axiomas estándar. Véase RECIBO.txt. El control check.py propaga y revierte los dos coeficientes afines de cada recorrido y verifica paridades y costes en cada paso. Se conservaron los objetos padre. La siguiente excepción ternaria de esta cadena empieza en t=29. La excepción diádica permanece abierta.
