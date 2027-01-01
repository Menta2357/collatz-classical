# Base0. Dos familias retiradas de la condición de transferencia

Se reduce la [condición anterior](../COLLATZ_BASE0_INVERSION95_20261212/CollatzResidualBase0Inversion95.lean#L43)
conservando cada una de sus restricciones. Se excluyen además todos los índices
$6+96j$ y la parte admisible de $84+128j$, para $j$ natural.
La [equivalencia integrada](CollatzResidualBase0Six84.lean#L45) es

```lean
CollatzResidualBase0Six84.convergence_iff_exterior :
  (∀ n : Nat, 0 < n → Converges n) ↔
    (∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
       ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
       ¬(∃ j, i=6+96*j) → i%128≠84 → Transfer i)
```

**La premisa universal de la derecha sigue abierta.** Para el mapa abreviado $F$,
E divide un par por 2 y O lleva un impar $x$ a $(3x+1)/2$. Escribimos $C(x)$
para la llegada a 1 y $P(i)$ para la transferencia $C(3i+2)\Rightarrow C(27i+20)$.
Los auxiliares se justifican por su pertenencia al conjunto que queda o por una
transferencia directa. No se supone que converjan todos los enteros menores.

## Orden de la deducción

1. Desde el dominio reducido, [transferOfPhase](Base0Phase84.lean#L186) recupera
   $P(i)$ para la fase 84 con $3\nmid i+1$. Así se obtiene [Outside6](CollatzResidualBase0Six84.lean#L26).
2. Con esa premisa, [transfer_class](Base0Exterior6.lean#L318) recupera la clase
   $6+96j$. El [resultado](CollatzResidualBase0Six84.lean#L32) es el residual anterior.
3. En sentido contrario basta restringir el dominio. Sólo al final se usa la
   equivalencia anterior con la convergencia universal.

Las dos clases son disjuntas. Las dos progresiones llamadas Nexo y Monks en el
módulo anterior están contenidas en la fase 84. Lean verifica ambas inclusiones.
El índice 3924 seguía pendiente, como acredita [fresh3924](Base0Phase84.lean#L222).

## Fase 84. Dos elecciones de auxiliares

Para $a=84+128j$ tal que $3\nmid a+1$, se usa $X(i)=3i+2$, $Y(i)=27i+20$ y
$P(i)=(C(X(i))\Rightarrow C(Y(i)))$. Aquí $C(n)$ afirma que la órbita abreviada
de $n$ alcanza 1. Los libros contienen el número de pasos, el número de impares
y el aditivo de $2^k F^k(x)=3^o x+B$. La inferencia lógica por $P$ no es un paso de la órbita.

Si $j\not\equiv170\pmod{256}$, se toman $u=63+96j$, $v=339+512j$.

| Par de orígenes | Palabras | Libros | Extremo común |
|---|---|---|---|
| $X(a),X(u)$ | EO y vacía | $(2,1,2)$ y $(0,0,0)$ | $191+288j$ |
| $Y(u),X(v)$ | vacía y OOEO | $(0,0,0)$ y $(4,3,23)$ | $1721+2592j$ |
| $Y(v),Y(a)$ | OEEEEEE y EEEEO | $(7,1,1)$ y $(5,1,16)$ | $215+324j$ |

En particular $a=3924$ corresponde a $j=30$. Los auxiliares son $2943$ y
$15699$. Los tres extremos comunes son $8831$, $79481$ y $9935$.

El factor $u+1=32(2+3j)$ es divisible por 8192 exactamente cuando $j=170+256k$.
En ese caso $a=21844+32768k$, y se cambia a $u=192a+229$, $v=24a+27$.

| Par de orígenes | Palabras | Libros | Extremo común |
|---|---|---|---|
| $X(a),X(u)$ | EOOOO y OEOEEEOEEEE | $(5,4,130)$ y $(11,3,85)$ | $165887+248832k$ |
| $Y(u),X(v)$ | OOEOOEEEEEEEE y OOEEOEOOEO | $(13,4,85)$ y $(10,6,2309)$ | $1119737+1679616k$ |
| $Y(v),Y(a)$ | OEEOEEEEEE y EEEEOOO | $(10,2,11)$ y $(7,3,304)$ | $124415+186624k$ |

Las tres confluencias de cada ruta transportan la convergencia de la forma
$$
C(X(a))\iff C(X(u))\Rightarrow C(Y(u))\iff C(X(v))\Rightarrow C(Y(v))\iff C(Y(a)).
$$
Las dos implicaciones son $P(u)$ y $P(v)$. Los auxiliares tienen rango cero
y residuos 31 y 19 módulo 32 en la primera ruta, 5 y 27 en la segunda.
Ninguno cae en las clases 6, 15, 20 o 28 módulo 32. Se comprueban además
las condiciones ternarias, el límite de reserva y las guardas de vecinos.
Una fuente ya cubierta por Direct se obtiene del teorema directo.
Para las demás basta el nuevo residual que excluye ambas familias.

## Clase 6. Dos rutas de longitud variable

Sean $u=1+24j$, $L=290+4096j$, $t=34+512j$, $v=40+576j$,
$r=5+81j$ y $s=23+324j$. Para un recorrido de $k$ pasos, $o$ impares y
aditivo $B$, el libro expresa $2^k F^k(x)=3^o x+B$. Cada fila tiene su propio
origen. Una transferencia lógica no suma pasos a ninguna órbita.

| Origen | Palabra | Libro | Destino |
|---|---|---|---|
| $X(a)$ | EE | $(2,0,0)$ | $X(u)$ |
| $X(L)$ | EEEOEEOEO | $(9,3,520)$ | $Y(u)$ |
| $X(L)$ | EEEOEEOEOO | $(10,4,2072)$ | $3s+2$ |
| $Y(L)$ | EOEEEEEEEE | $(10,1,2)$ | $s$ |
| $X(v)$ | EOEE | $(4,1,2)$ | $s$ |
| $X(t)$ | EEEO | $(4,1,8)$ | $X(a)$ |
| $Y(t)$ | EOEEEEEEO | $(9,2,262)$ | $X(r)$ |
| $X(v)$ | EOEEOO | $(6,3,98)$ | $3X(r)+2$ |
| $Y(v)$ | EEOOEE | $(6,2,20)$ | $Y(r)$ |
| $Y(a)$ | EOOEO | $(5,3,46)$ | $Y(r)$ |

## Prueba de la elección de ruta

En todos los casos basta llegar a $C(X(v))$. Aplicar $P(v)$ y usar las dos
últimas filas devuelve $C(Y(a))$. La convergencia se transporta en ambos sentidos
entre dos cortes de una misma órbita. Las implicaciones $P$ se usan únicamente
de $X$ hacia $Y$.

1. Si $3\nmid j$, las transferencias admitidas $P(u)$ y $P(L)$ llevan de
   $C(X(a))$ a $C(Y(u))$, después a $C(X(L))$, $C(Y(L))$ y $C(X(v))$.
2. Si $3\mid j$, se escribe $D=6+81j=2^h c$ con $c$ impar. Se tiene
   $s+1=4D$ y $X(r)+1=3D$. Para cualquier $x+1=2^m b$ con $b$ impar,
   si $d=3^m b$ es 3 módulo 4, los brazos de $3x+2$ y $x$ llegan por
   $O^m EE$ y $O^m EO$ al mismo $(3d-1)/4$. Los libros del sufijo son
   $(m+2,m,3^m-2^m)$ y $(m+2,m+1,3(3^m-2^m)+2^{m+1})$.
   Se reutiliza [suffixBooks](../COLLATZ_BASE0_DIRECT27_20261212/Base0Direct27.lean#L79).
   Las fases impares $d_L=3^{h+2} c$ y $d_R=3^{h+1} c$ satisfacen
   $d_L=3d_R$. Por tanto exactamente una es 3 módulo 4.
   - Si es $d_L$, se usa $x=s$, $m=h+2$ y $b=c$. El encuentro demuestra
     $P(L)$ directamente, aunque $L$ no sea admisible. Se termina por la primera ruta.
   - Si es $d_R$, se usa $x=X(r)$, $m=h$ y $b=3c$. De $C(X(a))$ se obtiene
     $C(X(t))$. Aplicando $P(t)$ y siguiendo el brazo de $Y(t)$ se llega a
     $C(X(r))$. El encuentro da $C(3X(r)+2)$, de donde sigue $C(X(v))$.

**No se necesita $P(r)$.** Siempre se tiene $3\mid r+1$. La única dependencia
de $t$ ocurre con $3\mid j$, cuando $t+1$ es 2 módulo 3. Que algún auxiliar
supere a $a$ es compatible con la prueba porque la premisa se restringe por
pertenencia, sin usar inducción por altura.

## Admisión y alcance

Los rangos de $u,L,t,v$ son $0,2,2,1$. Ninguno es 6, 15, 20 ni 28 módulo 32.
Los dos primeros filtros de vecinos fallan por congruencia o porque el numerador
requerido es impar. Se exige además $3\nmid i+1$ y $8192\nmid i+1$. En $L$
la primera condición sólo vale cuando $3\nmid j$. En $t$ sólo falla cuando
$j$ es 2 módulo 3. Si una fuente cumple la guarda directa de los 27 prefijos,
su transferencia ya está demostrada. En caso contrario se usa el residual más pequeño.

La clase 6 módulo 32 consta de 6, 38 y 70 módulo 96. La condición ternaria
descarta 38 y admite 6 y 70. Todas tienen rango 3, quedan fuera de las dos
guardas de vecinos y de los soportes anteriores. La retirada de 6 módulo 96
elimina así una de las dos clases admitidas en este sector. La progresión
tiene densidad $1/96$ en los índices naturales. Esta cifra no estima la
densidad de llegada a 1 ni el porcentaje de la conjetura resuelto.

Para $j=0$ se obtiene $a=6$, $t=34$, $r=5$ y $v=40$. El brazo de $X(t)=104$
llega a $X(a)=20$. El de $Y(t)=938$ llega a $X(r)=17$.
Los recorridos $17\to26\to13\to20$ y $53\to80\to40\to20$ muestran
el encuentro directo. Desde $X(v)=122$ se llega a 53, mientras que
$Y(v)=1100$ e $Y(a)=182$ llegan a 155. Los únicos puentes lógicos de esta
ruta son $P(34)$ y $P(40)$.

## Recuento de índices en papel

Cada índice $a=84+128j$ está en la fila $a=20+32(2+4j)$. Es la única fila posible
de los 27 prefijos. En ella $s+1=108(2+3j)$. El rango vale 1 y el filtro ternario
admite dos de cada tres valores de $j$. Por las guardas de la fila y el soporte
de W768 no hay otras pérdidas antes de descontar Direct y R0-95.

Escribiendo $2+3j=2^n w$ con $w$ impar, la prueba directa anterior se activa
si $3^{n+5}w\equiv3\pmod4$. Para cada $n$ hay dos clases de $j$ módulo
$2^{n+2}$ de esa valoración, puesto que 3 es invertible. Una sola cumple
la fase directa. La condición ternaria es independiente por el teorema chino
de los restos. La cola de $n\ge m$ tiene densidad $2^{-m}$ porque exige una
clase módulo $2^m$. Por tanto la suma sobre $n$ es válida y deja, antes de
las dos exclusiones R0-95, la proporción $1/128\cdot 2/3\cdot 1/2=1/384$
entre **todos los índices naturales**.

Todo $3924+2^{21}r$ está dentro de la fase 84, con $j=30+16384r$.
Aquí $2+3j=4(23+12288r)$, por lo que la fase es invertida. Las dos progresiones
anteriores disjuntas ya cubrían una proporción
$\frac23(2^{-25}+2^{-28})=3/2^{27}$ de los índices tras el filtro ternario.
Así la contribución estrictamente nueva de la fase 84 es
$1/384-3/2^{27}$. La clase 6 módulo 96 es disjunta y enteramente admisible,
por lo que el incremento conjunto sobre R0-95 es
$5/384-3/2^{27}=5242871/402653184$.

Este recuento mide índices de obligaciones retiradas respecto a una referencia
precisa. No mide la densidad de originales que alcanzan 1, ni una fracción
de la conjetura resuelta. Tampoco se suma el 9/128 de la salida anterior,
que usa un denominador distinto.

## Evidencia y reproducción

Las tres hojas se compilaron con Lean 4.21.0 y se reimportaron por separado.
Los [recibos portátiles](receipts.json) identifican los originales por SHA-256.
Las transcripciones de [6](AuditBase0Exterior6.txt), [84](AuditBase0Phase84.txt)
y [la integración](AuditCollatzResidualBase0Six84.txt) incluyen 16 declaraciones
en total y sólo axiomas estándar. Se distinguen por nombre los archivos de
auditoría de cada módulo. Los objetos compilados se identifican por sus huellas
y no se incluyen en el paquete.

Desde esta carpeta en el repositorio completo, ejecute `python3 -IB verify.py`.
El programa verifica manifiestos, 161 fuentes de dependencias, registros de
axiomas y veinte recorridos con sus dos coeficientes afines. Los datos de
[6](books6.json) y [84](books84.json) dan por fila el origen $i_0$, el incremento
de $i$, el brazo X o Y, la palabra, pasos, impares, aditivo, destino inicial e
incremento del destino. Los ejemplos de sufijos y el recuento en papel se
mantienen separados de las pruebas Lean.

Para comprobar las pruebas desde las fuentes con Lean 4.21.0 instalado, la opción
`python3 -IB verify.py --lean` reconstruye las dependencias y las auditorías en
un directorio temporal. La verificación ordinaria de integridad no invoca Lean.
