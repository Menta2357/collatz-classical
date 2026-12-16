# Reducciones hasta fase 69 y extensión local 522

Lote incremental sobre `90e561f5a94ef580ac761ad6fa92ae5e48261aee`, la publicación de fase 13. Cada paso de la tabla preserva la equivalencia entre la convergencia universal de Collatz y su `Remaining0`. Las fases son residuos de índices de transferencias `C(3*i+2) → C(27*i+20)` módulo 2048 y se retiran dentro del dominio admitido de la etapa anterior.

| Fases retiradas | Recibo de integración |
|---|---|
| 21, 25 | `f9e84eb4` |
| 1, 27, 31 | `d1166da4` |
| 33, 37 | `2695cbb5` |
| 39, 677 | `82f48d4d` |
| 29 | `79f7e1b0` |
| 217, 1557 | `89570be1` |
| 43 | `784154d9` |
| 49 | `631c72ac` |
| 55, 57, 69 | `a12b9022` |

La última integración certifica 51 clases nuevas de índices módulo 55296, con las guardas exactas de admisión, y mantiene el índice 73 en el exterior. Sigue abierta la premisa universal `Remaining0`. El rango de 521 dependencias y las 15 rutas certificadas de su hoja local incluyen la sustitución de una fuente de la fila 451. La ganancia integrada procede únicamente de las fases indicadas. [Integración final](lean/CollatzResidualBase0Rank0P53Phase55_57_69.lean) · [Selector](lean/P53Phase521.lean) · [Libros físicos de las rutas](lean/P53Routes521.lean)

## Extensión local de balance

El recibo `3c5a29fe` acredita el paso a 522 dependencias con un peso de 16386 en la fase 73. El cambio de fuente de `73+1048576*t` a `13+196608*t` se verifica en relojes X 7/3 e Y 20/16. Su transferencia queda condicionada a la admisión puntual de las hojas fuera de 73 con el origen fijo. `noCoverage521` en 73 y `noCoverage522` en 85 refutan la cobertura universal por cadenas afines con pendientes compatibles, fuentes impares y precio `4096*R(j)<729*R(a)`. En ambos índices la transferencia puntual es verdadera. `terminalTest` aporta una condición necesaria para los terminales independientes. La equivalencia integrada sigue siendo la de 55/57/69. [Balance y obstrucción 521](lean/P53Obstruction.lean) · [Cambio de fuente](lean/P53Bridge73.lean) · [Control 85](lean/P53Next.lean) · [Condición de terminales](lean/P53Terminal.lean)

## Evidencia y procedencia

Ejecutar desde el checkout con Python 3.10 o posterior.

    python3 -IB outputs/COLLATZ_P53_PHASE69_BALANCE522_20261216/verify.py

El verificador coteja las huellas, la clausura transitiva, las actas de reimportación de Lean 4.21.0 y la aritmética de los 244 brazos de 521, las tablas de rango y los controles de 522. Los objetos Lean auditados se identifican mediante sus huellas. [Fuentes fijadas](dependencies.json) · [Recibos y actas](receipts.json) · [Manifiesto](SHA256SUMS)

Las actas atribuyen las integraciones a K2, la formalización de fase 21 a Regla común y fase 25 a Reentradas. Nexo aportó rutas, particiones y reparaciones, y certificó las hojas de sustitución registradas con ese origen. Codex principal formalizó los selectores y rangos de las etapas posteriores y el balance 522. Monks preparó y verificó este paquete.
