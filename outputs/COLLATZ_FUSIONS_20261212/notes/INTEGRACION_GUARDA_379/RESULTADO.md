# Guarda completa de Base0 y sexta familia de Base65

`Base0GuardBase65Six.convergence_iff_remaining` establece la equivalencia entre la convergencia de todos los naturales positivos y `Base0WholeGuard.Remaining0 ∧ Base0GuardBase65Six.Remaining65`.

La guarda de Base0 es $t=41580+131072j$, $j\ge0$. Lean comprueba que contiene las dos familias retiradas anteriormente. El parámetro de la familia D/R corresponde a $j=44525+524288s$. El encuentro 32/32 corresponde a $j=3+4\lfloor t/524288\rfloor$. La inducción de `Base0WholeGuard.restore` usa el encuentro 32/32 cuando $j\equiv3\pmod4$ y una transferencia en un índice menor elegible en las otras tres clases.

El residual de Base65 incorpora la fila D2 379, $U=100100+2654208m$, además de las cinco exclusiones previas. El padre `D2Row379LowResidual` certifica la disjunción, los recorridos desde el origen histórico y las dos transferencias de `LowResidual0` en índices menores que $U$. La integración recupera `LowResidual0` desde el residual de Base0 y aplica ese certificado al mismo $Y(U)$ y sus libros.

El mecanismo de la fila 379 conserva abierta la transferencia universal `restOne`. Quedan pendientes los dos complementos de la equivalencia.

[Equivalencia Lean](../../lean/Base0GuardBase65Six.lean) · Auditoría · Recibo
