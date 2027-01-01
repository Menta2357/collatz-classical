# Fusión de los residuos Base0 y Base65

`CollatzResidualEleven.convergence_iff_remaining` reduce la convergencia universal a la conjunción de `CollatzExceptionsResidual.Remaining0` y `CollatzResidualEleven.Remaining65`. Para consumir los certificados de Base65, la prueba recupera primero `LowResidual0` por inducción fuerte. Cada transferencia conserva su índice original y reutiliza los recorridos y libros de sus certificados. [Teorema](../../lean/CollatzResidualEleven.lean)

| Frente | Resultado integrado | Evidencia |
|---|---|---|
| Base0 y Nexo | En la admisión de \(t\equiv620\pmod{1024}\) con reserva exacta \(10\le h\le12\), se incluyen dos guardas certificadas. Una usa \(\mathrm{highG}\equiv2431\pmod{16384}\) con \(k\le10\) y \(e\) impar. La otra usa \(v+1=8192e\) y \(e\equiv319\pmod{512}\). | [Integración Base0](../../lean/CollatzExceptionsResidual.lean) |
| K2–Cogentic con Base0 | Una regla de dos transferencias en índices menores cubre \(t\equiv9437,13533\pmod{524288}\), las fases 183 y 121. | [Libros y activación](../K2_COGENTIC/R5_SIGUIENTES/RESULTADO.md) |
| Monks–Ansari con Base65 | Para \(p=43+2^{25}r\) y \(t=32768p\), los antecedentes se encuentran en 57 y 29 pasos abreviados. La transferencia en el índice menor de Base0 permite retirar la progresión. | [Recorridos y costes](../MONKS_ANSARI/OTRO_CILINDRO/RELEVO.md) |

Las tres nuevas familias de Base65 son disjuntas entre sí y de las ocho que ya excluía `CollatzResidualEight`. Las dos de K2 tienen índice par y la de Monks–Ansari índice impar. Las dos progresiones de Monks–Ansari se distinguen por el parámetro módulo 8.

## Resultados de los otros dos encargos

- D2–Cobertura. El representante mixto de la fila 615 consigue rango cero y admisión Base65. El prefijo del antecedente ya tiene nueve pasos impares, mientras que los encuentros uniformes propuestos admiten a lo sumo ocho. La transferencia de esta clase y la hipótesis global `restOne` siguen abiertas. [Aritmética exacta](../D2_COBERTURA/ROW615_MIXTO/RESULTADO.md)
- Tao–Lau–R21. La contabilidad por originales da en papel una fracción positiva de certificados en una progresión larga para umbrales seleccionados. Sigue pendiente hacer que la masa total sin certificado dentro de plazo tienda a cero. [Estimación y ejemplo](../TAO_LAU/CERTIFICADOS_EN_PROGRESION/RELEVO_COLLATZ.md)

Los dos residuos de la equivalencia siguen abiertos.
