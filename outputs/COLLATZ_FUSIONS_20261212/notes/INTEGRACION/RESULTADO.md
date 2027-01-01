# Base65 con cinco familias retiradas

`Base65FiveResidual.convergence_iff_remaining` prueba que la convergencia de todos los naturales positivos equivale a `Base0DRExit.Remaining0 ∧ Base65FiveResidual.Remaining65`.

El nuevo complemento de Base65 mantiene las tres exclusiones previas y añade dos familias.

| Familia | Índice histórico | Dependencia |
|---|---|---|
| K2–Cogentic, DoubleShadow46 | $U=82903337907320+300578991243264s$, con $t\equiv144605\pmod{524288}$ | Una transferencia de `LowResidual0` en un índice menor que $U$. |
| D2, fila 151 | $U=30764+165888m$ | Tres transferencias de `LowResidual0` completo. Los índices auxiliares son mayores que $U$. |

Los certificados padres prueban que ambas familias son disjuntas de las tres que ya estaban excluidas. `new_families_disjoint` certifica la disjunción mutua mediante sus residuos 42104 y 30764 módulo 165888.

Para consumir la fila D2, la equivalencia recupera primero `LowResidual0` desde `Base0DRExit.Remaining0`. La familia retirada de Base0 se restituye con `Base0DRExit.transfer`, que carece de premisas residuales. Esta restitución evita usar la fila D2 para justificar su propia hipótesis.

La integración aplica los certificados existentes a los mismos índices y conserva sus libros físicos. Siguen abiertos el complemento de Base0, el resto de Base65 y la premisa universal `restOne` de la tabla D2.

[Equivalencia Lean](../../lean/Base65FiveResidual.lean) · Auditoría · Recibo
