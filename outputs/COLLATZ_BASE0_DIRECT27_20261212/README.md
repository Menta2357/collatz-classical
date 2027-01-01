# Dos reducciones de la condición exterior de Base0

El [teorema integrado](CollatzResidualBase0Direct27.lean#L35) usa el mapa abreviado
$F(x)=x/2$ si $x$ es par y $F(x)=(3x+1)/2$ si es impar.
Sea $C(x)$ la llegada a 1 y $P(i)$ la implicación $C(3i+2)\Rightarrow C(27i+20)$.

```lean
CollatzResidualBase0Direct27.convergence_iff_exterior :
  (∀ n : Nat, 0 < n → Converges n) ↔
    (∀ i, LowRank i → Eligible0 i → ¬CollatzResidualBase0W768Complete.Removed i →
      i % 32 ≠ 15 → ¬Base0Direct27.Direct i → Transfer i)
```

**La premisa universal de la derecha sigue abierta.** Se conserva la
[reducción anterior](../COLLATZ_BASE65_SELECTOR_20261212/CollatzResidualBase65Selector.lean#L28)
y sus condiciones de [rango y admisión](../COLLATZ_FUSIONS_20261212/lean/VecinosResiduals.lean#L9)
y [exclusión](../COLLATZ_BASE0_W768_FULL_20261212/CollatzResidualBase0W768Complete.lean#L14).
Por ejemplo, los índices $6+96j$ siguen en el dominio de la premisa. Esta observación
no implica que falle su transferencia.

## Qué se recupera y en qué orden

1. [Base0Direct27](Base0Direct27.lean) establece $P(i)$ sin hipótesis inductiva
   para la salida directa de los [27 prefijos](prefixes.txt). Tras el prefijo
   aparecen $3s+2$ y $s$, con los brazos intercambiados en la fila 260.
   Si $s+1=2^h c$ con $c$ impar y $d=3^h c\equiv3\pmod4$, ambos ejecutan
   $h$ pasos impares y después EE y EO, respectivamente. El punto común es
   $(3d-1)/4$. La fase $d\equiv1\pmod4$ queda fuera de esta regla.
   Para $i=19$ el encuentro ocurre en 38 tras siete pasos desde 59 y 533.
2. [Base0Outside15](Base0Outside15.lean) toma $i=15+32j$ y usa las
   transferencias de $u=6i+4$ y $v=288i+226$. Ambos índices cumplen las
   condiciones de admisión y quedan fuera del resto 15. Los tres encuentros
   transportan la convergencia con las dos implicaciones en su sentido válido.
   Los libros contienen pasos, impares y aditivo, de modo que
   $2^k F^k(x)=3^o x+B$.

| Brazos | Palabras | Libros | Terminal |
|---|---|---|---|
| $X(i),X(u)$ | O, EE | (1,1,1), (2,0,0) | $71+144j$ |
| $Y(u),X(v)$ | vacía, EEEO | (0,0,0), (4,1,8) | $2558+5184j$ |
| $Y(v),Y(i)$ | EOEEEOEEEE, OEOOO | (10,2,38), (5,4,103) | $1079+2187j$ |

En [restoreSin15 y restore](CollatzResidualBase0Direct27.lean#L17)
se recuperan primero los casos directos. Por tanto se puede usar un auxiliar
que caiga en uno de ellos sin asumir el resultado buscado para la clase 15.
La equivalencia anterior sólo se invoca tras esta reconstrucción.

El [recuento de guardas](ADMISION.md) es un argumento aparte, en papel.
La proporción $47/768$ se refiere a los índices de transferencia retirados
respecto de todos los índices naturales. No mide la proporción de órbitas
convergentes ni el avance porcentual de la conjetura.

## Reproducción

En una copia completa del repositorio, ejecute desde esta carpeta con Python 3.10+ el siguiente comando.

```sh
python3 -IB verify.py
```

Se cotejan los manifiestos, 155 dependencias fuente y el módulo integrado,
las tres auditorías de importación y los 54 recorridos de los prefijos.
El control de $h=0,30$ recompone 216 caminos afines para dos longitudes.
La prueba Lean admite cualquier $h$ que cumpla la condición. El verificador
también comprueba los seis caminos de la clase 15.

Los [recibos portátiles](receipts.json) conservan las huellas de los originales,
fuentes, objetos y registros de importación. Los binarios no se distribuyen.
Las tres hojas se compilaron con Lean 4.21.0 y se reimportaron por separado.
Las 13 declaraciones auditadas usan sólo axiomas estándar. Véanse
[directos](AuditBase0Direct27.txt), [clase 15](AuditBase0Outside15.txt)
e [integración](AuditCollatzResidualBase0Direct27.txt).

El control por defecto reutiliza los recibos. Para una reproducción completa
opcional con Lean 4.21.0 activo, `python3 -IB verify.py --lean` reconstruye
las dependencias y las auditorías en un directorio temporal.
