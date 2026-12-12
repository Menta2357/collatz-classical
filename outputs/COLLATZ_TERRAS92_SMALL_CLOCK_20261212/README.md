# Terras · Certificado interno de los primeros cruces pequeños

[Terras92SmallControlClosed.firstDescentClosed](Terras92SmallControlClosed.lean) demuestra el primer descenso para el mapa abreviado F, que aplica x/2 en cada paso par y (3x+1)/2 en cada paso impar.

Se parte de un natural N ≥ 2. Sea k el primer reloj en que 3^d < 2^k, donde d cuenta las operaciones impares desde N hasta ese corte. Se supone que dicho k existe, que el prefijo contiene exactamente 92 rachas impares y que d ≤ 2300. Entonces

    F^k(N) < N
    F^j(N) ≥ N para todo j < k
    2^k F^k(N) = 3^d N + additive N k.

La conclusión conserva el original, el reloj y el aditivo. La nueva firma prescinde de las premisas externas SmallClockControl, Inputs y Weaver86. Quedan fuera la existencia general del cruce y el caso de más de 2300 impares. La variante anterior para *hasta* 92 rachas sigue teniendo sus propias hipótesis.

## Cómo se elimina la premisa

El [verificador recurrente](Terras92SmallControlBase.lean) sigue la misma órbita, el numerador del coeficiente, su denominador y el reloj. El lema `crossesNSound` transforma un resultado positivo en un cruce en los primeros 135 pasos. Los [100 bloques](Terras92SmallControlCertificates.lean) cubren 99 intervalos de 1000 originales y los últimos 998. La unión es exactamente 2 ≤ N < 100000.

El lema `smallClockControl` deduce que el primer cruce de cada original de ese intervalo ocurre como máximo en el paso 135. Si ocurriera después, un prefijo anterior ya tendría coeficiente menor que uno. El teorema final aplica este lema al [resultado acotado](../COLLATZ_TERRAS92_BOUNDED_20261212/Terras92Bounded2300.lean) que exige al menos 248 pasos para 92 rachas.

## Reproducción

Conserve los paquetes hermanos [Terras 92 acotado](../COLLATZ_TERRAS92_BOUNDED_20261212) y [dependencias](../COLLATZ_FUSIONS_20261212). Desde este directorio ejecute `python3 -IB verify.py` con Python 3.10 o posterior para contrastar los manifiestos, recibos, intervalos y dependencias y repetir el control aritmético externo. El resultado esperado es `99998 135 35655 1`, con máximo único en N = 35655. Esta comprobación externa es independiente de la demostración en Lean.

Para compilar la cadena en un directorio temporal con Lean 4.21.0 y ejecutar la [auditoría separada](Terras92SmallControlClosedAudit.lean), use `python3 -IB verify.py --lean`. Los [recibos resumidos](receipts.json) incluyen las huellas de las fuentes, objetos y recibos originales, las dependencias cotejadas por recuento y los axiomas declarados. La ejecución original reutilizó las dependencias congeladas. Se omiten rutas locales y binarios.
