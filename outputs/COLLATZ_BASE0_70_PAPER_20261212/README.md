# Base0. Tres subfamilias de 70 módulo 96

**Prueba en papel y verificación aritmética.** La última equivalencia en Lean sigue siendo
[Six84](../COLLATZ_BASE0_SIX84_20261212/CollatzResidualBase0Six84.lean#L45).
Esta entrega no modifica su definición ni acredita la convergencia universal.

Sea $F(x)=x/2$ si $x$ es par y $F(x)=(3x+1)/2$ si es impar.
Sea $C(x)$ la llegada a 1. Para $X(i)=3i+2$, $Y(i)=27i+20$, escribimos
$P(i)=(C(X(i))\Rightarrow C(Y(i)))$. Todos los parámetros son naturales.

## Enunciado y premisa exacta

En $a=70+96j$, sea $S$ el conjunto de índices $a$ que cumplen alguna de las tres condiciones

- $j=633+1024t$,
- $j=7+128t$,
- $j=64t$.

Supóngase $P(i)$ para los índices del [dominio de Six84](../COLLATZ_BASE0_SIX84_20261212/CollatzResidualBase0Six84.lean#L11)
que **quedan fuera de $S$**. Las rutas siguientes recuperan $P(a)$ en $S$.
No se supone la convergencia de todos los menores. El primer caso es un encuentro
directo sin premisa. Los otros dos usan transferencias del exterior o encuentros
que ya están justificados.

Los tres tipos de índice tienen rango $\nu_2(a+2)=3$, cumplen
[Eligible0](../COLLATZ_FUSIONS_20261212/lean/VecinosResiduals.lean#L12)
y están en la clase 6 módulo 32. Por ello evitan el
[soporte 28](../COLLATZ_BASE0_W768_FULL_20261212/CollatzResidualBase0W768Complete.lean#L20),
las fases 15 y 20 y los [27 prefijos](../COLLATZ_BASE0_DIRECT27_20261212/prefixes.txt).
Se distinguen de la clase 6 módulo 96. Para los auxiliares, si se cumple la
condición directa de los 27 prefijos se usa su prueba independiente.

## Dos primeras familias

Sean $A=60838+98304t$, $B=742+12288t$, $u=418+6912t$, $v=208+3456t$. Cada libro $(k,o,b)$ satisface $2^k F^k(x)=3^o x+b$ en el mapa abreviado. Un encuentro permite transportar convergencia en ambas direcciones. Una transferencia $P$ sólo permite pasar de $C(X)$ a $C(Y)$.

| Cortes comparados | Libro izquierdo | Libro derecho | Mismo destino |
|---|---|---|---|
| $X(A), Y(A)$ | $(15,6,16684)$ | $(15,4,16522)$ | $4061+6561t$ |
| $X(B), X(u)$ | $(6,2,44)$ | $(2,0,0)$ | $314+5184t$ |
| $Y(u), X(v)$ | $(6,1,2)$ | $(5,3,58)$ | $530+8748t$ |
| $Y(B), Y(v)$ | $(12,5,1118)$ | $(7,3,148)$ | $1190+19683t$ |

El primer encuentro prueba $P(A)$ sin una hipótesis de inducción. Para $B$ se parte de $C(X(B))$, se pasa a $C(X(u))$, se aplica $P(u)$, se pasa a $C(X(v))$, se aplica $P(v)$ y se concluye $C(Y(B))$. Los auxiliares tienen rangos 2 y 1, con residuos 2 y 16 módulo 32. Cumplen las guardas de admisión y quedan fuera de las tres familias objetivo. Si se cumple Direct se usa la transferencia directa ya probada. En caso contrario bastan las transferencias admitidas por el residual que aún conserva esos índices. Los márgenes son $B-u=324+5376t$ y $B-v=534+8832t$.

En $a=70+96j$, las dos familias corresponden a $j=633+1024t$ y $j=7+128t$. Son disjuntas porque $633\bmod128=121$. Aportan juntas $9/1024$ de los parámetros $j$. El cálculo sólo se refiere a esas dos reglas. No estima el porcentaje de la conjetura ni excluye otras coberturas.

## Tercera familia y dependencia de la fase 15

Para $j=64t$, se tiene $D=70+6144t$. Se usan $p=34+3072t$, $q=3+324t$ y $r=39+3456t$. Son menores que $D$. El factor $q+1=4(1+81t)$ falla la condición de reserva precisamente cuando $t=1871+2048s$. En esa excepción $D=11495494+12582912s$ y se usa sólo $z=179616+196608s$.

| Cortes comparados | Libro izquierdo | Libro derecho | Mismo destino |
|---|---|---|---|
| $X(D),X(p)$ | $(11,2,140)$ | $(10,2,88)$ | $1+81t$ |
| $Y(p),X(q)$ | $(10,3,1298)$ | $(2,2,5)$ | $26+2187t$ |
| $Y(q),X(r)$ | $(2,1,1)$ | $(7,4,89)$ | $76+6561t$ |
| $Y(r),Y(D)$ | $(7,3,85)$ | $(11,5,766)$ | $227+19683t$ |
| $X(D),X(z)$ en la excepción | $(22,2,140)$ | $(16,2,14)$ | $74+81s$ |
| $Y(D),Y(z)$ en la excepción | $(22,12,69144554)$ | $(16,12,6311756)$ | $39326633+43046721s$ |

**Punto de integración.** Si $t\equiv3\pmod8$, entonces $q\equiv15\pmod{32}$. La transferencia de $q$ no se puede tomar literalmente del residual reducido. La [prueba de la fase 15](../COLLATZ_BASE0_DIRECT27_20261212/Base0Outside15.lean#L81) se puede especializar a sus dos dependencias reales $6q+4$ y $288q+226$. Tienen residuos 30 y 2 módulo 32, fuera del sector 6. Sus tres encuentros se comprobaron por separado en el verificador. Los dos auxiliares pueden ser mayores que $D$, por lo que su justificación usa la pertenencia al exterior o una prueba directa. No invocar la premisa amplia de la fase 15 sin haberla reconstruido.

La tercera familia es disjunta de las dos primeras, que tienen $j$ impar. La unión de las tres reglas supone **$25/1024$** de los parámetros $j$ de este sector.

Esta proporción se refiere al parámetro $j$ entre todos los naturales.
No mide llegadas a 1 ni fracción de la conjetura demostrada.

## Cómo verificar

Ejecute `python3 -IB verify.py` en esta carpeta del repositorio completo con Python 3.9 o posterior.
El resultado debe coincidir con [REPLAY.txt](REPLAY.txt). En cada tramo, el
programa representa cada valor por el par (constante, pendiente). Antes de cada
paso comprueba que la pendiente es par, de modo que la paridad de la constante
determina ese paso para todos los parámetros. Calcula la palabra E/O y verifica
simultáneamente la identidad del libro en ambos coeficientes. Los trece encuentros
incluyen los tres que justifican la reutilización local de la fase 15.

Las [huellas](SHA256SUMS) cubren la nota, el control y la salida, además de las
fuentes previas que definen las condiciones utilizadas. El control es aritmético.
La deducción por transferencias de las tres familias sigue pendiente de formalización
e integración en Lean. No se recompiló ninguna dependencia.
