# Reservas 10–12 de Base0 y ocho exclusiones de Base65

`CollatzResidualEight.convergence_iff_remaining` establece la equivalencia entre la convergencia de todos los naturales positivos y `Base0Orders10To12.Remaining0 ∧ CollatzResidualEight.Remaining65`.

La regla de Nexo cubre el productor $t\equiv620\pmod{1024}$ cuando la reserva exacta es 10, 11 o 12 y el pivote satisface `Admitted`. Las alternativas de admisión y los límites de los auxiliares de rango alto figuran en `Base0Orders10To12.edge`. Lean verifica que la nueva regla contiene toda la guarda anterior $t=41580+131072j$. El índice producido por $t=620$ da un caso cubierto fuera de esa guarda. Las reservas y pivotes que quedan fuera de estas condiciones siguen en el residual.

El residual de Base65 incorpora dos familias nuevas sobre las seis anteriores.

| Familia | Parámetro histórico | Dependencia |
|---|---|---|
| K2–Cogentic, fase 245 | $t\equiv5341\pmod{524288}$ | Dos transferencias de `LowResidual0` en índices menores. |
| Monks–Ansari | $p=95+2^{24}r$, $t=32768p$ en su productor | La transferencia de la etiqueta posterior, admisible en `LowResidual0`. Los antecedentes físicos se encuentran en relojes 56 y 28. |

El padre de K2 certifica su separación de las seis exclusiones anteriores. El índice de Monks es impar y Lean certifica su separación de las siete familias pares. La integración usa los mismos certificados físicos de los orígenes y conserva sus historias y costes. Siguen abiertos los dos complementos y la premisa universal `restOne` de D2.

[Equivalencia Lean](../../lean/CollatzResidualEight.lean) · Auditoría · Recibo
