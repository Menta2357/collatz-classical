# Base0 · Todos los órdenes del productor 620

[La prueba Lean](CollatzResidualBase0Historical620.lean) establece `all_orders` para todo natural t ≡ 620 módulo 1024 bajo la hipótesis `Outside`. El índice original es w(t) = 63484 + 73728t. La conclusión transfiere la llegada a 1 desde X(w) a Y(w). El [informe](RESULTADO.md) detalla las cinco rutas y sus costes.

La [unión de seis fases](../COLLATZ_BASE0_PHASE103_20261212/sisters/CollatzResidualBase0OrdersComplete.lean) dejaba t ≡ 6764 módulo 8192. El nuevo índice intermedio permite entrar por 20/2 y 9 pasos y conservar el [retorno de 25/16](../COLLATZ_BASE0_H13_RETURN_20261212). El [intento anterior](../COLLATZ_BASE0_H13_ENTRY_20261212) usaba otro índice. La inducción [rank_route](../COLLATZ_FUSIONS_20261212/lean/CollatzResidualBase0WholeQ.lean) cubre el rango variable.

El teorema `convergence_iff_remaining` incorpora esta exclusión a Base0 y conserva `CollatzResidualP2H0.Remaining65`. Siguen abiertas las dos obligaciones universales, `Remaining0` y `Remaining65`.

## Reproducción

Desde este directorio y con los dos paquetes de dependencias en sus ubicaciones del repositorio, ejecute `python3 -IB verify.py`. Verifica los manifiestos SHA-256, los recorridos afines y la disponibilidad de las fuentes Lean. Para repetir únicamente la aritmética basta `python3 -IB check.py`.

Con Lean 4.21.0 disponible, `python3 -IB verify.py --lean` reconstruye las dependencias necesarias en un directorio temporal y ejecuta la [auditoría independiente](AuditHistorical620.lean). La [verificación original](RECIBO.txt) reutilizó los objetos de los módulos previos. La reimportación informa de los axiomas de 16 declaraciones. Las huellas de los objetos binarios identifican el entorno original y el paquete distribuye las fuentes.
