# Base0 hasta rango cero

Sea `C(n)` la convergencia a 1 y `Transfer i` la implicación `C(3*i+2) → C(27*i+20)`. El rango de un índice de transferencia es `ν₂(i+2)`.

**La equivalencia vigente es `CollatzResidualBase0Rank0.convergence_iff_odd`.** Para la convergencia universal de los naturales positivos, la obligación equivalente es probar `Transfer i` para cada índice impar con `Eligible0 i`, `i % 32 ≠ 15` y `¬ Base0Direct27.Direct i`. Esa obligación residual sigue abierta.

| Etapa Lean | Obligación que queda |
|---|---|
| [Rank02](lean/CollatzResidualBase0Rank02.lean) | Transferencias históricamente admisibles de rangos 0, 1 y 2. |
| [Rank01](lean/CollatzResidualBase0Rank01.lean) | Transferencias históricamente admisibles de rangos 0 y 1. Usa la partición no recursiva y dos retornos orientados en `Y`. |
| [Rank0](lean/CollatzResidualBase0Rank0.lean) | Transferencias impares con las tres guardas de la equivalencia vigente. `fresh24` acredita una familia par que todavía exigía la etapa Rank01. |

[Full70](../COLLATZ_BASE0_FULL70_20261212) es el punto de partida publicado. La cadena nueva incluye las dos etapas de Rank02, las hojas parciales y el cierre de rango 2. Para rango 1, [128/96](lean/Base0Rank1_128.lean) prueba transferencias condicionales bajo `Outside0`, [la ampliación](lean/Base0Rank1Complete.lean) certifica las cadenas restantes y Rank0 integra la cobertura. Los recibos distinguen las hojas condicionales de las equivalencias integradas.

## Evidencia reproducible

Desde la raíz del repositorio, con Python 3.10 o posterior:

```sh
python3 -IB outputs/COLLATZ_BASE0_RANKS_20261213/verify.py
```

El verificador comprueba [el manifiesto](SHA256SUMS), [los recibos portátiles](receipts.json), [la cadena de fuentes fijadas](dependencies.json) y las [salidas de auditoría](audit). La certificación registrada proviene de compilaciones y reimportaciones independientes con Lean 4.21.0.

El [control afín](data/physical.json) se extrae de las filas usadas en los certificados y conserva las huellas SHA-256 de las tablas originales. Compara los enunciados `Path` con los datos y reproduce ambos coeficientes, la palabra física, los impares y el aditivo. Los 931 encuentros de tabla aportan 1862 libros físicos, incluidos los retornos de rango 2. Se comprueban aparte los cuatro trayectos de recurrencia y el caso cero. Estos recuentos en papel describen transferencias de índices y trayectos, sin estimar densidad de convergencia.

Para reconstruir en un directorio temporal la cadena fijada y reimportar las auditorías, añada `--lean` al comando anterior con Lean 4.21.0 en el entorno.
