# Dos encuentros en la primera salida invertida de Base0

[El resultado integrado](CollatzResidualBase0Inversion95.lean#L57) conserva los filtros de la
[equivalencia anterior](../COLLATZ_BASE0_DIRECT27_20261212/CollatzResidualBase0Direct27.lean#L35)
y añade dos exclusiones disjuntas. **La condición universal de la derecha sigue abierta.**

```lean
CollatzResidualBase0Inversion95.convergence_iff_exterior :
  (∀ n : Nat, 0 < n → Converges n) ↔
    (∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
       ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i → Transfer i)
```

[El rango y la admisión](../COLLATZ_FUSIONS_20261212/lean/VecinosResiduals.lean#L9)
y [Removed](../COLLATZ_BASE0_W768_FULL_20261212/CollatzResidualBase0W768Complete.lean#L14)
se conservan. Nexo y Monks son los nombres de las dos progresiones en la hoja.
Cada transferencia se demuestra por un encuentro independiente del residual.

## Orientación y relojes

Se usa el mapa abreviado $F$ con paso E de $x$ a $x/2$ en par y paso O a $(3x+1)/2$
en impar. Sea $C$ la llegada a 1, $X(i)=3i+2$, $Y(i)=27i+20$ y
$P(i)=(C(X(i))\Rightarrow C(Y(i)))$. En la fila 20, para
$a=3924+2097152r$, los dos brazos alcanzan **en orden invertido**
$Y(b),X(b)$ a los 11 pasos, con $b=4191+2239488r\equiv95\pmod{1024}$.
Se necesita $C(Y(b))\Rightarrow C(X(b))$. Invocar $P(b)$ en esta dirección
sería incorrecto. Diez pasos después queda el par $(3x-1,x)$ con $x=8953+4782969r$.

| Familia | Índice original $a$ | Libro de $X(a)$ | Libro de $Y(a)$ | Extremo común |
|---|---|---|---|---|
| [Par](Base0Inversion95Even.lean), $r=10+16t$ | $20975444+33554432t$ | $(25,15,48671446)$ | $(25,13,45482800)$ | $26909237+43046721t$ |
| [Impar](Base0Inversion95Monks.lean), $r=65+128t$ | $136318804+268435456t$ | $(28,16,236191874)$ | $(28,14,226625936)$ | $65580878+129140163t$ |

El libro $(k,o,B)$ expresa $2^k F^k(n)=3^o n+B$. En la rama par el paso 22 da dos
vecinos $A,A+1$ con $A\equiv4\pmod8$. EEO y OEE confluyen.
En la impar se obtiene $9K-1,K$ con $K=x/2\equiv25\pmod{64}$. EEEEEO y OEOOEE confluyen.
El encuentro en cada caso vale para todo $t\ge0$. Por ejemplo, $a=54529876$ da
$F^{25}(163589630)=F^{25}(1472306672)=69955958$.

## Alcance del recuento y límite de una plantilla

Por la admisión original, $r\not\equiv1\pmod3$. En la fila par aportan índices nuevos
los $t\not\equiv0\pmod3$ y en la impar los $t\not\equiv1\pmod3$.
El conteo por congruencias es independiente de Lean. Por cada 384 valores consecutivos
de $r$, 256 son admisibles y las dos familias incluyen 16 y 2, respectivamente.
El cociente $18/256=9/128$ se refiere sólo a este conjunto de parámetros.
No estima la proporción de órbitas que alcanzan 1. El caso $r=0$ queda fuera de ambas familias.

La clase $a=6+96j$ se mantiene. El siguiente límite es aritmético y sólo descarta
una plantilla. Con $u=1+24j<a$, EE lleva $X(a)$ a $X(u)$. Incluso disponiendo de $P(u)$
faltaría pasar de $C(z)$ a $C(3z-4)$ para $z=Y(u)=47+648j$, pues EO lleva $Y(a)$ a $3z-4$.
En los prefijos uniformes OOO y OEO las únicas parejas de cortes con igual pendiente
son 2/2 y 3/3. Las diferencias son 4 y 6. Después la paridad depende de $j$.
Siguen posibles otros enlaces o una partición de la familia.

## Reproducción

Ejecute `python3 -IB verify.py` desde este directorio en el repositorio completo.
Comprueba manifiestos, fuentes de las dependencias, registros de auditoría, palabras,
pendientes y aditivos. El control de enteros por sí solo no verifica pruebas Lean.
Para reconstruir en un directorio temporal con Lean 4.21.0 use
`python3 -IB verify.py --lean`. Se reutiliza el plan de dependencias del paquete anterior.
Los [recibos](receipts.json) identifican las tres compilaciones y reimportaciones locales.
Las auditorías se publican con nombres distintos para poder convivir en un directorio.
Las huellas de objetos son las de la ejecución original. Los binarios quedan fuera del paquete.
