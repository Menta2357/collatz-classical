# Base65 de rango uno · transferencia de la familia 956

La [hoja de Lean](CollatzResidualBase65_956.lean) integra una nueva familia sobre [K2 temprano](../COLLATZ_K2_EARLY_20261212). Mantiene sin cambios la premisa exterior de [W768](../COLLATZ_BASE0_W768_FULL_20261212).

```lean
CollatzResidualBase65_956.convergence_iff_remaining :
  (∀ n : Nat, 0 < n → Converges n) ↔
    (CollatzResidualBase0W768Complete.Remaining0 ∧ CollatzResidualBase65_956.Remaining65)
```

**Los dos miembros de la conjunción siguen abiertos.** La nueva definición de Remaining65 conserva las condiciones Former y la exclusión Early. Añade la exclusión de los índices $a=956+1296j$ para todo $j$ natural, incluido cero.

## Dos encuentros con los mismos extremos originales

Escribimos $X(i)=3i+2$, $Y(i)=27i+20$ y $C(x)$ para la llegada a 1. La transferencia en $i$ significa $C(X(i))\Rightarrow C(Y(i))$. Usamos $F(x)=x/2$ en los pares (E) y $F(x)=(3x+1)/2$ en los impares (O). El libro $(k,o,B)$ expresa $2^k F^k(x)=3^o x+B$.

| Inicio | Palabra | Libro | Destino |
|---|---|---|---|
| $X(a)$ | EO | (2,1,2) | $2153+2916j$ |
| $X(v)$ | OOEE | (4,2,5) | $2153+2916j$ |
| $Y(a)$ | EEEO | (4,1,8) | $4844+6561j$ |
| $Y(v)$ | OEEOEE | (6,2,11) | $4844+6561j$ |

El auxiliar $v=1275+1728j$ supera a $a$. El teorema `source` lo admite porque tiene rango cero, cumple Eligible0 y es 27 módulo 32, fuera del soporte de W768. Bajo Remaining0, el primer encuentro permite pasar de $C(X(a))$ a $C(X(v))$. La transferencia en $v$ da $C(Y(v))$, y el segundo encuentro recupera $C(Y(a))$. La prueba conserva por separado los cuatro relojes.

## Descuento exacto

En la parametrización original $a=308+324s$, la familia corresponde a $s=2+4j$. La fila D2-151 ya abarcaba $30764+165888m$, exactamente $j=23+128m$. La prueba de `fresh_iff` descarta todos los demás solapamientos con las exclusiones anteriores. Por `freshPhase_iff` y `freshPhase_count`, quedan **127 de 512** clases nuevas de $s$ al descontar $s=94$ módulo 512. La fracción sólo describe este parámetro de rango uno.

## Reproducción

[Recibo portátil](receipts.json) · [Auditoría](Audit.lean) · [Salida original](audit.txt). Lean 4.21.0 compiló la hoja e importó el resultado en un proceso separado. Se cotejaron 284 archivos heredados y once declaraciones. Los únicos axiomas usados son subconjuntos de propext, Classical.choice y Quot.sound. El recuento de clases no requiere axiomas.

Desde esta carpeta del repositorio, ejecutar `python3 -IB verify.py` para comprobar los manifiestos, las 142 fuentes heredadas, las paridades y los coeficientes afines. Para reconstruir de forma independiente en un directorio temporal con Lean 4.21.0 se puede ejecutar `python3 -IB verify.py --lean`. La publicación reutilizó los recibos sin recompilar. Los [contrastes en papel](../COLLATZ_FOUR_CHECKS_20261212) son independientes de esta equivalencia.
