# Terras · Primer descenso con 92 rachas y hasta 2300 pasos impares

Sea F(x) = x/2 para x par y (3x+1)/2 para x impar. Para N ≥ 2 se supone que k es el primer índice con 3^d < 2^k, donde d cuenta los pasos impares hasta ese corte. Para exactamente 92 rachas impares y d ≤ 2300, [la hoja Lean](Terras92Bounded2300.lean) prueba bajo el control de pequeños indicado abajo que

    F^k(N) < N
    F^j(N) ≥ N para todo j < k
    2^k F^k(N) = 3^d N + additive N k

El resultado presupone la existencia del primer cruce. Quedan fuera los casos de más de 2300 pasos impares.

## Hipótesis y alcance

- `firstDescentWithSmallControl` requiere `SmallClockControl`. Para 2 ≤ N < 100000, todo primer cruce del coeficiente tiene k ≤ 135. El [control independiente de enteros](control_135.py) verifica esta afirmación fuera de Lean. La premisa sigue explícita en el teorema.
- `firstDescentFromInputs` utiliza la hipótesis `finiteRange` de [TerrasUniform91.Inputs](../COLLATZ_FUSIONS_20261212/lean/TerrasUniform91.lean) para N ≤ 100000.
- `firstDescentAtMost92FromWeaver` abarca hasta 92 rachas en el mismo intervalo de d y añade la hipótesis Weaver86 para la rama previa de hasta 91 rachas.

## Verificación

Lean deduce que la última transición parte de un par, k es la longitud binaria de 3^d y k ≥ d + 92. Resultan d ≥ 156 y k ≥ 248. Para H = 100000, el verificador de Lean certifica las 2145 desigualdades

    3^d (H+1)^92 < 2^k H^92    para 156 ≤ d ≤ 2300.

El [contraste exacto](terras92_bounded2300_verify.py) da el menor margen relativo en d = 1636 y k = 2593. Para los 99998 originales pequeños, el primer cruce máximo se alcanza sólo en N = 35655, con k = 135. El control de pequeños comprueba la identidad afín en cada prefijo.

Desde este directorio, ejecute `python3 -IB verify.py` con Python 3.10 o posterior. Se necesitan las [dependencias publicadas](../COLLATZ_FUSIONS_20261212). El programa comprueba las huellas, la resolución de importaciones y los dos controles de enteros. Añada `--lean` para reconstruir las importaciones y ejecutar la [auditoría independiente](AuditTerras92Bounded2300.lean) con Lean 4.21.0.

El [extracto de los recibos](receipts.json) conserva las huellas de las fuentes, objetos y recibos originales, el número de dependencias cotejadas y los axiomas declarados. La ejecución original reutilizó las dependencias congeladas. Se omiten rutas locales y binarios.
