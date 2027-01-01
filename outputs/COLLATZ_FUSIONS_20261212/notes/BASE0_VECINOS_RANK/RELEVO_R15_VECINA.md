# RELEVO COLLATZ · vecina impar de reserva 15

**Dictamen:** STOP acotado del nuevo enlace central. Papel y diagnóstico
exacto; no se ha probado `Transfer(w(t))` ni se ha abierto Lean.

## Objetivo y dominio (azul y blanco)

Se fija la guarda completa

`r = 4 + 2^25(2j+1) = 33554436 + 2^26j`, `j∈Nat`,

`t=104451692+2^28r`, `e=11166689+28697814r`,
`U=2·3^12e`, `N=w(t)`.

Es la fase de orden 10, `σ=3` y reserva exacta 15.
`ν₂(r−4)=25`, luego es disjunta de la guarda integrada por Nexo
`r=4+2^162j`. El padre para un pago exterior es
[`CollatzResidualBase0OrdersNoReserve.lean`](../../lean/CollatzResidualBase0OrdersNoReserve.lean),
con recibo.
Banthia no aporta la activación de ninguna fuente de esta nota.

## Cambio de segundo auxiliar (verde)

Se conservan los extremos `A=U−19` y `B=U−5`. La primera fuente es
`I=2U/9−5=4·3^10e−5`, con
`X(I) --O; reloj 1, impares 1, aditivo 1--> A`.

En lugar del auxiliar de 11 pasos del ensayo anterior, el prefijo
físico de `B` ahora es

`B --OEEOEEOOOEOOOEE; reloj 15, impares 8, aditivo 60307--> Y(J)`,

`J=(243U−23254)/32768`, `X(J)=(729U−4226)/32768`.

La igualdad `Y(J)=F^15(B)` y la integridad de `J` se verifican en
toda la guarda indicada. De hecho, al avanzar `j` una unidad,

`ΔU=2^28·3^27`, `ΔN=9·2^67`,
`ΔI=2^29·3^25`, `ΔJ=2^13·3^32`.

El incremento de `B` conserva los 15 signos de su palabra;
el de `J` conserva su etiqueta módulo 8192 y su resto módulo 73728.
En el primer punto `r=33554436`,

`N=664082873519395469308`,
`I=227442333990200388223`,
`J=7589971686349002823`.

Los márgenes `N−I=436640539529195081085` y
`N−J=656492901833046466485` son positivos y crecen, pues
`ΔN>ΔI,ΔJ`. Para ambos índices se tiene rango 0;
`(I+1)%3=(J+1)%3=2`,
`(I+1)%8192=2688`, `(J+1)%8192=6216`,
`I%4=J%4=3`, y los restos de soporte son 35455 y 14407,
distintos de 63484. Por tanto **ambos usos adicionales de `Outside`
están admitidos en toda la rama**, sin `LowResidual0` global ni cambio
del origen.

## Brazos exteriores conservados (blanco)

El contraste de un representante y el levantamiento por los
incrementos diádicos conservan estos libros separados en toda la rama:

| Origen → destino | Reloj | Impares | Aditivo |
| --- | ---: | ---: | ---: |
| `X(N) → X(v)` | 25 | 13 | 128486974 |
| `X(a) → X(v)` | 8 | 4 | 260 |
| `Y(a) → X(b)` | 18 | 11 | 889238 |
| `Y(b) → U−19` | 4 | 0 | 0 |
| `X(I) → U−19` | 1 | 1 | 1 |
| `Y(v) → U−5` | 14 | 9 | 55861 |
| `U−5 → Y(J)` | 15 | 8 | 60307 |
| `X(a(t)) → Y(v)` | 12 | 11 | 176123 |
| `Y(N) → Y(a(t))` | 13 | 4 | 5080 |

Aquí `a=(256v+30)/81`, `b=(19683v+7395)/1024`,
`a(t)=627+729t`. Las fuentes `a`, `b` y `a(t)` también mantienen
`LowRank`, `Eligible0` y resto exterior en esta rama: sus rangos son
6, 1 y 0; los restos de `i+1` módulo 3 son 2, 1 y 1, y módulo
8192 son 5055, 4437 y 5120; los restos de soporte módulo 73728
son 13246, 69972 y 37887. Los tres están bajo el mismo `N`: los
márgenes iniciales son 564357965076079879230, 57569982878861100712
y 657516624403786212349, y sus incrementos son menores que `ΔN`.
En `b=4c`, `(9c+1)%16=14` excluye `NeighborGuard`; las otras dos
fuentes dan restos 2 y 3 módulo 4. Las etiquetas y los libros
no dependen de convergencia previa. Si el enlace central se cerrara,
estos libros y los pagos `Outside` devolverían la implicación al
`Y(N)` original.

## Filtro previo y primer bloqueo (negro)

El único enlace pendiente del diseño es
`C(Y(I)) ⇔ C(X(J))`. Sus entradas afines son

`Y(I)=6U−115`, `X(J)=(729U−4226)/32768`.

Para libros con relojes `p,q`, impares `o_L,o_R` y aditivos
`A_L,A_R`, la igualdad en una progresión afín exige **primero**

`p=q+16`, `o_R=o_L−5`,
`A_L−65536A_R=19493·3^o_R`.

Se preseleccionaron sólo nueve cortes `q=0,…,8` (`p=16,…,24`).
En el primer miembro de la rama los pares de impares fueron

`(10,0),(11,1),(12,2),(13,3),(14,3),(14,3),(14,3),(15,4),(16,5)`.

La diferencia `o_L−o_R` es 10 u 11; la requerida es 5.
**Primer falsador:** `q=0,p=16`, con diferencia 10.
Los incrementos de `Y(I)` y `X(J)` son divisibles por `2^29` y
`2^13`, respectivamente, así que los nueve prefijos y este fallo
de pendiente se conservan para **todo** `j` de la guarda. No se
calculó un enlace más largo ni se usó la igualdad de interceptos
como si estuviese satisfecha.

## Decisión y siguiente obligación (azul)

La nueva fuente `J` activa el segundo brazo en toda la rama, pero
no prueba la transferencia original: falta un enlace central que
respete a la vez pendiente, intercepto y terminal físico. El STOP
abarca este diseño y los nueve cortes declarados; **toda la rama
vecina sigue pendiente**. La siguiente prueba debe cambiar de
nuevo la fuente intermedia o el tipo de enlace y filtrar esas tres
condiciones antes de calcular palabras más largas. No se toca Base65.
