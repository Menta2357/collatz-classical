# Base65 de rango uno · fase s = 4m

La [hoja de Lean](K2VecinosS4.lean) integra toda la fase $s=4m$ para el índice $a=308+324s$. En combinación con la [familia 956](../COLLATZ_BASE65_956_20261212), esto cubre todos los parámetros pares de este rango bajo la premisa exterior de [W768](../COLLATZ_BASE0_W768_FULL_20261212).

```lean
K2VecinosS4.convergence_iff_remaining :
  (∀ n : Nat, 0 < n → Converges n) ↔
    (CollatzResidualBase0W768Complete.Remaining0 ∧ K2VecinosS4.Remaining65)
```

**Ambas obligaciones universales siguen abiertas.** La nueva definición de Remaining65 conserva Former, la exclusión Early y la de 956. Añade la exclusión de los índices $308+1296m$ para todo $m$ natural, incluido cero.

## Cambio de auxiliar

Sea $F$ el mapa abreviado que lleva un par $x$ a $x/2$ (E) y un impar a $(3x+1)/2$ (O). Escribimos $X(i)=3i+2$, $Y(i)=27i+20$ y $C(x)$ para la llegada a 1. Transfer en el índice $i$ es la implicación de $C(X(i))$ a $C(Y(i))$. Cada libro $(k,o,B)$ significa $2^k F^k(x)=3^o x+B$.

El [contraste anterior](../COLLATZ_FOUR_CHECKS_20261212) obtenía terminales distintos en el brazo Y a los 4 y 6 pasos. Con $a=308+1296m$ se elige ahora $v=4386+18432m$.

| Inicio | Palabra | Libro | Destino |
|---|---|---|---|
| $X(v)$ | EEEOEEO | (7,2,88) | $X(a)=926+3888m$ |
| $Y(a)$ | EEEE | (4,0,0) | $521+2187m$ |
| $Y(v)$ | EOEEEEEEEEO | (11,2,1030) | $521+2187m$ |

Desde la hipótesis $C(X(a))$, el primer recorrido permite concluir $C(X(v))$. Aunque $v>a$, el auxiliar cumple Eligible0, tiene rango dos y es 2 módulo 32, fuera del soporte de W768. El teorema `source` obtiene la transferencia de $v$ usando sólo Remaining0. Se deduce $C(Y(v))$, y el terminal común devuelve $C(Y(a))$. El paso lógico conserva la dirección de la implicación.

## Qué añade al resultado anterior

Lean prueba en `row379_iff` que la fila D2-379 coincide exactamente con $m=77+2048h$. En `fresh_iff` prueba que los demás valores de m estaban pendientes tras las exclusiones previas. En el parámetro original s esta coincidencia es $s=308$ módulo 8192.

Por aritmética de las clases, la nueva contribución es **2047 de 8192 fases** de s. La familia 956 cubre $s=2$ módulo 4 y aportaba 127 de 512 fases, que son 2032 de 8192. Las fases son disjuntas. Las dos reducciones juntas aportan 4079 de 8192 fases y las otras 17 fases pares ya estaban cubiertas por D2-151 y D2-379. Estas cuentas se refieren exclusivamente al parámetro de rango uno. No son una estimación de la proporción de enteros que convergen.

## Reproducción

[Recibo portátil](receipts.json) · [Auditoría](Audit.lean) · [Salida original](audit.txt). La versión corregida compiló y se reimportó en Lean 4.21.0. Se verificaron 286 huellas heredadas y ocho declaraciones con axiomas incluidos en propext, Classical.choice y Quot.sound. El recibo válido corresponde a la fuente con SHA-256 `a4c52ec654602cd1de1924d170a94adb1b0da75bf7f5a6cd11c37081ab5fca8e`.

Desde esta carpeta del repositorio, ejecutar `python3 -IB verify.py` para comprobar los manifiestos, las 143 fuentes heredadas, las paridades, los dos coeficientes de cada recorrido y los recuentos anteriores. Para una reproducción independiente se puede ejecutar `python3 -IB verify.py --lean` con Lean 4.21.0 en el entorno. Esta opción compila las dependencias en un directorio temporal y ejecuta la auditoría. La publicación reutilizó los recibos de compilación y reimportación sin recompilar.
