# Base65 se deduce de la condición exterior de Base0

El [teorema integrado](CollatzResidualBase65Selector.lean#L28) reduce las dos
condiciones anteriores a la primera, sin cambiar su definición.

```lean
CollatzResidualBase65Selector.convergence_iff_remaining :
  (∀ n : Nat, 0 < n → Converges n) ↔ CollatzResidualBase0W768Complete.Remaining0
```

**Remaining0 sigue abierta.** Esta equivalencia no demuestra la conjetura de
Collatz. La [versión desplegada](CollatzResidualBase65Selector.lean#L35)
pide una transferencia para cada índice de rango bajo que cumpla Eligible0
y esté fuera del conjunto Removed de [W768](../COLLATZ_BASE0_W768_FULL_20261212).
El rango es la valoración en 2 de $i+2$, estrictamente menor que 14.
Hay infinitos índices en la obligación pendiente.

## Qué se deduce

Sea $F(x)=x/2$ si $x$ es par y $F(x)=(3x+1)/2$ si es impar.
Sea $C(x)$ la llegada a 1 en algún número finito de pasos, incluido cero.
Para $X(i)=3i+2$ e $Y(i)=27i+20$, la transferencia $P(i)$ es
$C(X(i))\Rightarrow C(Y(i))$.

[transfer](CollatzResidualBase65Selector.lean#L10) demuestra que **bajo Remaining0**
vale $P(a)$ para todo $a\equiv65\pmod{81}$, sin restricción de rango sobre $a$.
No se presupone que $X(a)$ converja para todo $a$. Los lemas
[lowResidual65 y remaining65](CollatzResidualBase65Selector.lean#L20)
recuperan tanto la obligación inicial de Base65 como su versión filtrada.
La ida de la equivalencia final conserva la primera componente del
[teorema anterior](CollatzResidualBase65Zero63.lean#L65).
En la vuelta se obtiene la segunda componente usando únicamente la primera.

| Rama de $a$ bajo $a\equiv65\pmod{81}$ | Justificación | Fases módulo 256 |
|---|---|---:|
| Impar | [32 filas módulo 64](Base65SelectorOdd.lean) | 128 |
| Resto 2 módulo 4 | [20 filas de módulos 64, 128 y 256](Base65SelectorTwo.lean) | 64 |
| Múltiplo de 4 | [Rango uno](../COLLATZ_BASE65_RANK_ONE_20261212/CollatzResidualBase65RankOne.lean#L22), $a=308+324s$ | 64 |

Las clases son disjuntas. Los módulos 256 y 81 son coprimos. Estos recuentos
describen la partición de índices, sin interpretación como densidad de órbitas.

## Transporte y coste

Cada fila de la [tabla](CollatzBase65Selector_20261212.py) incluye progresiones
afines para $a,u,v$ y seis palabras. E es un paso par y O uno impar.
Cada recorrido conserva un libro $(k,o,B)$ con $2^k F^k(x)=3^o x+B$.
Los tres encuentros enlazan $X(a)$ con $X(u)$, $Y(u)$ con $X(v)$ y
$Y(v)$ con $Y(a)$. Partiendo de $C(X(a))$, se aplican $P(u)$ y luego
$P(v)$. Ambos auxiliares satisfacen LowRank y Eligible0 y evitan el resto
28 módulo 32, por lo que [outside](../COLLATZ_BASE0_W768_FULL_20261212/CollatzResidualBase0W768Complete.lean#L25)
los obtiene del exterior. En particular $3\nmid u+1$ y $3\nmid v+1$
mientras que $3\mid a+1$. Ninguna transferencia de Base65 se emplea como hipótesis.

Por ejemplo, en la primera fila $a=65$, $u=11224$ y $v=25255$ para el parámetro cero.

| Origen | Libro | Otro origen | Libro | Punto común |
|---:|---|---:|---|---:|
| 197 | (1,1,1) | 33674 | (10,2,38) | 296 |
| 303068 | (2,0,0) | 75767 | (0,0,0) | 75767 |
| 681905 | (11,3,85) | 1775 | (4,4,65) | 8990 |

El paso previo para $a=63+64j$ con $4096\nmid a+1$ usaba $u=6a+4$
y $v=54a+42$. Se conservan sus [recorridos](Base65ZeroPaths.lean),
[admisión y frescura](Base65ZeroAdmission.lean) y
[equivalencia](CollatzResidualBase65Zero63.lean).
La nueva fila 63 emplea otros auxiliares. La progresión anterior queda
incluida dentro de Base65 sin contarla dos veces.

## Evidencia y reproducción

Las seis hojas se comprobaron con Lean 4.21.0 y se importaron por separado.
Los [recibos portátiles](receipts.json) conservan las huellas originales,
las huellas de los objetos locales y las dependencias axiomáticas de 29
declaraciones. Los binarios quedan fuera de la entrega.
La [auditoría final](AuditCollatzResidualBase65Selector.txt) muestra
las cinco firmas. Los tres lemas de transferencia usan propext y Quot.sound.
Las equivalencias también usan Classical.choice.

Desde esta carpeta en el árbol completo de la propuesta, con Python 3.10
o posterior, ejecutar

```sh
python3 -IB verify.py
```

Se cotejan los manifiestos, la [salida del cálculo entero](REPLAY.log),
las fases por congruencias y los 312 libros de las 52 filas por una
[segunda comprobación](audit_books.py) que reconstruye los aditivos y
los factores de las pendientes. Se comprueba también el conector anterior de
63 módulo 64 y la cadena de 153 fuentes, de las cuales 152 son dependencias
de la integración. Esta revisión utiliza las reimportaciones registradas.
Para reconstruir en un directorio temporal con Lean 4.21.0 disponible, ejecutar

```sh
python3 -IB verify.py --lean
```
