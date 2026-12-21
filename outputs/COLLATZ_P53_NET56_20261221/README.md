# Bloque reproducible hasta 1107 NET56

Este lote parte del commit `3bc83c8739bb99bed309c5f2efe0aa5b21c89f5d` y acaba en la integración local `a1ff1236`. Cada etapa preserva la equivalencia entre la convergencia universal de Collatz y su respectivo `Remaining0`. Los recortes se refieren a obligaciones de transferencia admitidas, con `Transfer i = (C(3*i+2) → C(27*i+20))` y `C` la llegada a 1.

| Etapa | Recibo | Exclusión dentro del residual anterior |
|---|---|---|
| R107 | 9023d580 | Progresión `Added135` |
| Fase 51 parcial | 426b3bf5 | `Covered` y `Joint51.Extra` con las guardas del selector |
| R23 par | 08e71118 | `47110604851+231928233984*w` |
| Fase 51 | ed7f265e | El resto de `51 mod 2048` |
| Fase 1569 | a122fee0 | `1569 mod 2048` |
| Multifase | 14729a32 | `405, 555, 1239, 2041 mod 2048` |
| Fase 829 | 4c4485a9 | `829 mod 2048` |
| 73/1107/85 | 2f1061bd | Fase 73, 17 clases guardadas de 1107 y 172 progresiones disjuntas de 85 |
| 1107 NET56 | a1ff1236 | 56 progresiones adicionales disjuntas de 1107 con `i % 54 ≠ 9` |

El libro de descenso conserva las ponderaciones de 522 para las 523 dependencias de `R107Adaptive.rows523`. `CollatzResidualBase0Rank0P53Phase1107Net56.strictly_new` certifica la disjunción con el corte anterior. El complemento de la fase 1107 y la premisa universal sobre el residual siguen abiertos. [Equivalencia publicada en este lote](lean/CollatzResidualBase0Rank0P53Phase1107Net56.lean) · [Rango de 523 dependencias](lean/R107Reduced.lean)

El bloqueo de portabilidad comienza en la siguiente integración, 1107 Nine (`9d63e90c`). Su cadena de imports alcanza `Entrada545875ExactWidened`, del que el recibo local identifica el objeto compilado. Falta la fuente necesaria para reproducir ese módulo desde el repositorio. NET15 y NET11 quedan después de ese límite.

## Verificación

Ejecutar desde el checkout con Python 3.10 o posterior.

    python3 -IB outputs/COLLATZ_P53_NET56_20261221/verify.py

Esta comprobación verifica 563 fuentes fijadas, nueve actas de reimportación de Lean 4.21.0, los libros de los siete encuentros directos de NET56, sus guardas y las 523 comparaciones de rango. Las huellas de los objetos auditados forman parte del manifiesto de dependencias. Los informes de axiomas se conservan en forma estructurada a partir de las reimportaciones registradas. [Dependencias](dependencies.json) · [Recibos](receipts.json) · [Manifiesto](SHA256SUMS)

Para reproducir la comprobación de Lean con Lean 4.21.0 instalado, el mismo verificador admite `--rebuild-with-lean /path/to/lean`. Esa opción compila la clausura en una carpeta temporal y ejecuta las hojas de reimportación por separado.
