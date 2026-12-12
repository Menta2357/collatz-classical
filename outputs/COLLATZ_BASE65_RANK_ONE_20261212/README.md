# Base65 · Transferencia de rango uno bajo Remaining0

La [integración](CollatzResidualBase65RankOne.lean) reúne las cuatro fases de
$a=308+324s$ para todo $s\ge 0$. El teorema `covered_iff` identifica exactamente
los índices $a\equiv65\pmod{81}$ con $\nu_2(a+2)=1$.

```lean
CollatzResidualBase65RankOne.transferFamily
  (rem : CollatzResidualBase0W768Complete.Remaining0) (s : Nat) :
  Transfer (308 + 324 * s)

CollatzResidualBase65RankOne.convergence_iff_remaining :
  (∀ n : Nat, 0 < n → Converges n) ↔
    (CollatzResidualBase0W768Complete.Remaining0 ∧ CollatzResidualBase65RankOne.Remaining65)
```

Las dos obligaciones universales siguen abiertas. La primera es literalmente
la de [W768](../COLLATZ_BASE0_W768_FULL_20261212). La segunda conserva Former,
Early, 956 y S4 y excluye además toda la familia indicada. El resultado
prueba una implicación bajo la primera obligación.

## El paso lógico

Sea $F(x)=x/2$ si $x$ es par (E) y $F(x)=(3x+1)/2$ si es impar (O).
Sea $C(x)$ la llegada a 1. Para $X(i)=3i+2$, $Y(i)=27i+20$, la transferencia
$P(i)$ es la implicación $C(X(i))\Rightarrow C(Y(i))$. Un libro $(k,o,B)$
expresa $2^k F^k(x)=3^o x+B$ con $o$ entradas impares.

En cada fase impar se parte de $C(X(a))$. El primer encuentro da $C(X(u))$.
Se aplica $P(u)$ y el segundo encuentro da $C(X(v))$. Se aplica $P(v)$ y
el tercer encuentro devuelve $C(Y(a))$. Las dos transferencias se obtienen
de la hipótesis exterior por admisión independiente. Los auxiliares cumplen
LowRank y Eligible0 y quedan fuera del soporte de las exclusiones de Base0,
que sólo afectan al residuo 28 módulo 32.

| Fase | $a$ | $u$ | $v$ | Rangos de $u,v$ | Residuos módulo 32 |
|---|---|---|---|---|---|
| [1](Base65Odd1.lean) | $632+1296j$ | $36000+73728j$ | $15187+31104j$ | 1, 0 | 0, 19 |
| [3](Base65Odd3.lean) | $1280+1296j$ | $18214+18432j$ | $3108642+3145728j$ | 3, 2 | 6, 2 |

| Fase | Primer recorrido | Segundo recorrido | Terminal |
|---|---|---|---|
| 1 | $X(a)$ EO (2,1,2) | $X(u)$ EOEOEEEEOEE (11,3,298) | $1424+2916j$ |
| 1 | $Y(u)$ EEOEEOOOEE (10,4,716) | $X(v)$ OOEO (4,3,23) | $76889+157464j$ |
| 1 | $Y(v)$ OEEEEEE (7,1,1) | $Y(a)$ EEOO (4,2,20) | $9611+19683j$ |
| 3 | $X(a)$ EO (2,1,2) | $X(u)$ EEOEEOOEE (9,3,196) | $2882+2916j$ |
| 3 | $Y(u)$ identidad (0,0,0) | $X(v)$ EEEOEEOEO (9,3,520) | $491798+497664j$ |
| 3 | $Y(v)$ EOEEEEEEEOEEEEEO (16,3,34322) | $Y(a)$ identidad (0,0,0) | $34580+34992j$ |

## Solapamientos

Para $s$ impar, `odd_live_iff` demuestra que antes de esta integración
el índice seguía pendiente exactamente cuando $s\not\equiv1\pmod{64}$.
El criterio comprueba los filtros de la [equivalencia anterior](../COLLATZ_BASE65_VECINOS_S4_20261212).
La aritmética de las clases es la siguiente.

| $s\bmod4$ | Casos anteriores entre los 2048 de la fase | Aporte neto |
|---|---|---|
| 0 | D2-379, $s\equiv308\bmod8192$ | 2047 |
| 1 | Early, $s\equiv1\bmod64$ | 1920 |
| 2 | D2-151, $s\equiv94\bmod512$ | 2032 |
| 3 | Ninguno | 2048 |

Los impares añaden 3968 de 8192 clases de $s$. Las dos fases pares
aportaron 4079 y se habían tratado otras 145. Sólo se cuenta el parámetro
de rango uno. Esta cuenta no da una densidad de originales que llegan a 1.

## Reproducción

Los [recibos portátiles](receipts.json) conservan las huellas SHA-256 de las
fuentes, objetos, auditorías y recibos originales. Se compilaron las dos
hojas y la integración con Lean 4.21.0 y se reimportó cada resultado por
separado. Se auditaron 9, 7 y 6 declaraciones respectivamente. Las tres
auditorías y sus salidas se distinguen aquí por el nombre del módulo.
Se cotejaron 288, 295 y 292 archivos heredados respectivamente, incluidas
las referencias de la integración a las hojas anteriores. Se reutilizaron
los objetos existentes durante la publicación.

Desde esta carpeta del repositorio, ejecutar `python3 -IB verify.py` comprueba
los manifiestos, las [146 fuentes heredadas](parents.sha256), los recibos y
las seis igualdades por paridad afín y coeficientes. Para una reproducción
completa con Lean 4.21.0 se puede ejecutar `python3 -IB verify.py --lean`.
Esta opción reconstruye las dependencias en un directorio temporal y ejecuta
las tres auditorías. Los binarios quedan fuera de la entrega.
