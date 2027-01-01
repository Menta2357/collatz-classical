# A11 · reducción por la familia 855

Paquete incremental sobre `7cbc8fba68a18deed92f082eaa5ebcb7d7254f4b`. Contiene 12 módulos Lean y los recibos de dos reimportaciones independientes en Lean 4.21.0.

`Base0A11855Complete.transferFamily` prueba `Transfer (343 + 512*t)` para todo `t : Nat` bajo `Base0A11855.Remaining0`. Aquí `Transfer i` significa `Converges (X i) → Converges (Y i)`, con `X i = 3*i+2` e `Y i = 27*i+20`. La prueba usa el auxiliar `b = 4642 + 6912*t`. Su transferencia se obtiene mediante 13 transferencias auxiliares y los 14 encuentros de la fila de rango 2 `34 + 192*j` con `j = 24 + 36*t`. El lema `Base0A11855.b_greater` certifica que `b` es mayor que el índice original.

Los dos encuentros de la familia conservan ambos orígenes y los libros (pasos abreviados, impares, aditivo).

| Brazo | Palabra | Libro | Terminal |
|---|---|---|---|
| `X(343+512*t)` | `OOO` | `(3,3,19)` | `3482+5184*t` |
| `X(b)` | `EE` | `(2,0,0)` | `3482+5184*t` |
| `Y(343+512*t)` | `OEOEOEEEO` | `(9,4,367)` | `1469+2187*t` |
| `Y(b)` | `EOEEEEEE` | `(8,1,2)` | `1469+2187*t` |

`CollatzResidualBase0Rank0A11855.convergence_iff_exterior` certifica la equivalencia siguiente. `PriorAdmitted` y `Removed` proceden de `CollatzResidualBase0Rank0A11Favorable`.

```lean
(∀ n : Nat, 0 < n → Converges n) ↔
  (∀ i, PriorAdmitted i → ¬Removed i → i % 2048 ≠ 443 →
    i % 256 ≠ 205 → i % 512 ≠ 343 → Transfer i)
```

`fresh4951` acredita que 4951 cumplía las guardas anteriores y ahora queda excluido. `pending2845` acredita que 2845 sigue en el exterior. La premisa universal de transferencia permanece abierta.

## Evidencia reproducible

- `SHA256SUMS` fija todos los archivos del paquete.
- `dependencies.json` fija las fuentes transitivas nuevas y las de la base publicada.
- `receipts.json` conserva las huellas de los recibos originales, las fuentes y los objetos auditados. `audit/` contiene las hojas de reimportación y sus salidas depuradas.
- `verify.py` verifica la integridad, el grafo, las actas de axiomas y los libros afines de los brazos nuevos y los citados de los módulos de rango 1 y 2. Recalcula la paridad, los dos coeficientes del terminal, los impares, el aditivo y los orígenes de la cadena especializada de rango 2. La comprobación de los libros es aritmética. Las actas Lean corresponden a las reimportaciones registradas.

```sh
python3 -IB <paquete>/verify.py --repository <checkout-de-la-base>
```

Si el paquete está dentro de `outputs/` en el checkout, basta con ejecutar `python3 -IB outputs/COLLATZ_A11_855_20261214/verify.py`.
