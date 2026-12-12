# Transferencia temprana de K2 y reducción exacta de Base65

Lean 4.21, 12 de diciembre de 2026. La equivalencia vigente es

```lean
CollatzResidualK2Early.convergence_iff_remaining :
  (∀ n : Nat, 0 < n → Converges n) ↔
    (CollatzResidualBase0W768Complete.Remaining0 ∧ CollatzResidualK2Early.Remaining65)
```

El nuevo `Remaining65` conserva la condición anterior completa y exige además que el índice no sea de la forma $632+20736p$. El teorema `former_iff` prueba que la conjunción de condiciones anteriores da exactamente la formulación de P2H0. La eliminación de la familia usa solamente el otro miembro de la conjunción global, el `Remaining0` exterior de W768. Ambas obligaciones universales permanecen abiertas.

## Transferencia empleada

La hoja [K2Early](K2Early.lean) toma $a=632+20736p$ y $v=843+27648p$. Usa $X(i)=3i+2$, $Y(i)=27i+20$ y el mapa abreviado $F$ con paso E en pares y O en impares. Cada libro satisface $2^k F^k(x)=3^o x+B$ con paridades físicas.

| Original | Palabra | k | o | B | Destino |
|---|---|---:|---:|---:|---|
| X(a) | EO | 2 | 1 | 2 | 1424+46656p |
| X(v) | OOEE | 4 | 2 | 5 | 1424+46656p |
| Y(a) | EEOOOOEO | 8 | 5 | 908 | 16220+531441p |
| Y(v) | OEEOOOOOEE | 10 | 6 | 1931 | 16220+531441p |

Aunque $v>a$, el índice v tiene rango cero, cumple Eligible0 y es 11 módulo 32. Toda exclusión de W768 es 28 módulo 32. Por ello `outside` proporciona la transferencia de v sin inducción por tamaño. Desde la convergencia de X(a), el primer encuentro da la de X(v), la transferencia da la de Y(v) y el segundo encuentro recupera la de Y(a). La implicación local desde A hacia X(e) de la ruta anterior sigue sin probarse y se evita aquí.

## Qué se retira por primera vez

`Fresh i` significa que el índice estaba en el dominio anterior y lo retira la regla temprana. Según `fresh_exact`, el índice $632+20736p$ es nuevo salvo si $p=18+27648t$ y se da una de las siguientes cuatro condiciones.

| Parámetro t | Exclusión anterior |
|---|---|
| 16 módulo 65536 | K2Transfer16 |
| 1245 módulo 4096 | Racha r=5, que incluye D12 y las selecciones de sombra |
| 3293 módulo 4096 | Fuente larga |
| 205275297879832349 módulo 2^58 | R26 |

Las cuatro condiciones se distinguen ya módulo 4096 por los restos 16, 1245, 3293 y 1821. Los índices de D2-151 y D2-379 tienen resto 4 módulo 8 frente al resto 0 de esta familia. Las otras exclusiones de Monks y P2-H0 son impares. Esta comparación sólo se refiere al dominio lógico de los índices.

`fresh_original` especializa el criterio a Base65K2.originalIndex. `fresh_R25` prueba que todos los parámetros $t=7437170461+2^{34}(8+2^{23}z)$ dan una retirada nueva. La [auditoría separada](AuditResidualK2Early.lean) aplica la transferencia con ese mismo índice original.

## Verificación y alcance

La [integración](CollatzResidualK2Early.lean) se apoya en [W768 completo](../COLLATZ_BASE0_W768_FULL_20261212). Para un índice i, Transfer(i) es la implicación de convergencia de X(i) a convergencia de Y(i). El certificado mantiene los dos recorridos con sus propios relojes.

Los [recibos portátiles](receipts.json) conservan las huellas de las fuentes, los objetos originales y los recibos locales. Se cotejaron 280 archivos heredados y ocho del certificado K2Early. Las compilaciones y las reimportaciones independientes finalizaron con código cero en Lean 4.21.0. Las salidas de [K2Early](K2Early.audit.txt) y de [la integración](CollatzResidualK2Early.audit.txt) contienen las firmas y los axiomas. El primer lector del registro de integración rechazó la línea de un teorema sin axiomas. Se corrigió el lector y se emitió el recibo a partir de los mismos registros. Los archivos Lean se mantuvieron intactos.

Desde esta carpeta, en una copia del repositorio con los paquetes anteriores, se puede comprobar la integridad, reproducir los cuatro recorridos afines y resolver los módulos con Python 3.

    python3 -IB verify.py

Para una reproducción independiente se puede añadir la opción siguiente con Lean 4.21.0 en el entorno. Esta opción compila las dependencias en un directorio temporal y ejecuta las dos auditorías.

    python3 -IB verify.py --lean

La publicación reutilizó los recibos originales sin recompilar. El control aritmético comprueba las identidades y los restos relevantes. La demostración del solapamiento exacto se encuentra en Lean. Las dos obligaciones de convergencia siguen abiertas.
