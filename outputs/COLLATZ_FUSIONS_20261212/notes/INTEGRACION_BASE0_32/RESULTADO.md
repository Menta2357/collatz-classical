# Segunda familia retirada de Base0

`Base0TwoResidual.transfer_of_parameter` demuestra la transferencia del índice histórico $u=w(t)$ para todo $t\equiv434796\pmod{524288}$. Recupera el parámetro original de `Base0Immediate46.t` mediante el cociente natural $t/524288$.

`historical_books` expone en ese mismo parámetro los dos caminos de Nexo. En 32 pasos abreviados cada uno, $X(u)$ y el $Y(u)$ original alcanzan $963874127+1162261467\lfloor t/524288\rfloor$. Los libros respectivos son `(32,16,5792792714)` y `(32,14,5783226776)`, con sus palabras de paridad completas.

La familia cumple `LowRank` y `Eligible0` y es disjunta de la retirada anteriormente por `Base0DRExit`. Su transferencia no requiere hipótesis residuales. `convergence_iff_remaining` retira ambas familias de Base0 y conserva las cinco exclusiones de `Base65FiveResidual.Remaining65`.

[Puente al parámetro](../../lean/Base0TwoResidual.lean) · Auditoría · Recibo
