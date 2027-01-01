# Base0 · Orden variable desde 13

**Prueba en papel y verificación aritmética.** El [resultado de retorno](RESULTADO.md) da una fuente exterior admisible para toda la progresión histórica pendiente de la [regla de seis fases](../COLLATZ_BASE0_PHASE103_20261212/sisters/CollatzResidualBase0OrdersComplete.lean). La [equivalencia Lean anterior](../COLLATZ_BASE0_PHASE103_20261212) queda intacta. Esta entrega no retira clases de Remaining0 ni de Remaining65.

## Primer bloqueo y alcance del cambio de fuente

Para $t=6764+8192z$, $z$ natural, escribimos $w=63484+73728t$, $q=602+729z$, $Y(i)=27i+20$. El primer intento buscaba una etiqueta $Y(b)$ sobre el propio recorrido. Desde $Y(w)$, los residuos módulo 27 de los pasos 0 a 13 son

    20 10 5 16 11 19 23 25 26 26 26 26 13 20

En el primer corte el índice es el propio $w$. El corte 13 da $a+1=8192q$. En el corte 16 la palabra EEEOEEEEOOOEEOEO tiene 6 pasos impares y aditivo 103064. El índice es $b=9216q-1$. Aunque $b<w$, falla la admisión porque $3$ divide $b+1$. Más generalmente los cortes $13+3k$ para $1\le k\le 4$ dan índices $b_k+1=2^{13-3k}9^k q$ que fallan por la misma razón. Este obstáculo sólo afecta a esos cortes.

Al hacer confluir dos recorridos distintos en el paso 25 del original, la nueva etiqueta $c$ sí cumple los [requisitos de rango y admisión](../COLLATZ_FUSIONS_20261212/lean/VecinosResiduals.lean). Aún hace falta llevar la convergencia de $3w+2$ a la de $3c+2$, conservando las premisas originales. La confluencia demostrada sólo resuelve el regreso.

## Reproducción

Con Python 3.10 o posterior, sin dependencias externas, ejecutar desde esta carpeta

    python3 check.py
    python3 audit.py

El primer programa verifica los dos recorridos afines, las paridades y los costes de cada prefijo. El segundo reconstruye las dos entradas en sentido inverso y comprueba el motivo del rechazo de los índices anteriores. Las huellas de los cuatro archivos constan en SHA256SUMS.
