# Base0 · Dos enlaces cubren t ≡ 8 módulo 9

## Alcance exacto

Para u = 508 + 768t y t = 8 + 9q con q natural, se retira la clase completa salvo t ≡ 741 módulo 1024. La primera instancia es u = 6652. El lema `indirect` demuestra la transferencia en el auxiliar c para todo q bajo el nuevo Remaining0. La condición diádica interviene sólo al regresar a la etiqueta u en `transfer`. La exclusión es disjunta de las anteriores por `disjoint` y cubre 1023 de cada 9216 parámetros t, sin implicación de densidad orbital.

El teorema `CollatzResidualBase0T8.convergence_iff_remaining` mantiene la equivalencia entre convergencia universal y la conjunción del nuevo Remaining0 con `CollatzResidualP2H0.Remaining65`. Ambas obligaciones siguen abiertas.

## Cómo cambia el enlace

Se usan X(x) = 3x+2, Y(x) = 27x+20 y P(x) = C(X(x)) ⇒ C(Y(x)), donde C significa llegar a 1. Para c = 2778402 + 4194304t siempre se cumple 3 ∣ c+1, así que falla la admisión directa. Se mantiene b = (c−2)/4 = 9083208 + 9437184q. Las rutas de TernaryReduction para las tres fases de (c+1)/3 módulo 9 sugieren separar dos relojes. Aquí se certifican directamente las paridades y los libros de los dos enlaces hasta las etiquetas necesarias.

* Si q = 3z, se utiliza v0 = 1033467298 + 3221225472z. Tiene rango 2 y resto 2 módulo 8.
* En las otras dos fases se escribe q = z+1 y se usa v1 = 526802280 + 268435456z. Tiene rango 1 y resto 0 módulo 8. El primer fallo posible de esta elección es 3 ∣ v1+1. Por `obstruction` sucede exactamente al ser z ≡ 2 módulo 3, cuando ya se aplica el primer enlace.

El índice b es de rango 1 y múltiplo de 8. El soporte retirado tiene siempre resto 4 módulo 8. La prueba obtiene P(b) y P(v) de Remaining0 fuera de ese soporte, sin suponer la convergencia de todos los menores.

## Relojes y costes

F divide por dos los pares y lleva un impar a (3x+1)/2. E y O representan estos pasos. En cada fila se verifica 2^k F^k(x) = 3^o x + B.

| Recorrido | Palabra | k | o | B |
|---|---|---:|---:|---:|
| X(c) → X(b) | EE | 2 | 0 | 0 |
| X(v0) → Y(b) | EEEOEEOOEO | 10 | 4 | 1688 |
| Y(v0) → Y(c) | EOEEEEEO | 8 | 2 | 134 |
| X(v1) → Y(b) | EOEEOOEO | 8 | 4 | 422 |
| Y(v1) → Y(c) | EEOOEE | 6 | 2 | 20 |

Desde C(X(c)) se deduce C(X(b)), luego C(Y(b)), C(X(v)), C(Y(v)) y C(Y(c)). Las transferencias son implicaciones lógicas. Se reutilizan las rutas start, between, left, right y finish de CollatzResidualBase0W768 para volver a Y(u), con los relojes de cada origen y los aditivos originales.

## Verificación

Lean 4.21 y reimportación independiente de dieciséis declaraciones, sólo axiomas estándar. Véase RECIBO.txt. El control check.py propaga y revierte los dos coeficientes afines de cada recorrido y verifica paridades y costes en cada paso. Se conservaron los objetos padre. La siguiente excepción ternaria de esta cadena empieza en t=11. La excepción diádica permanece abierta.
