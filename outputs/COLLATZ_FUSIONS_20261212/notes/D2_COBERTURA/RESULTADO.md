# RELEVO COLLATZ · D2, fila 151

11 de diciembre de 2026.

## Enunciado comprobado

Para todo $m\ge0$, si se cumple `LowResidual0`, se cumple
`Transfer (30764 + 165888*m)`. Esta progresión pertenece al dominio
pendiente de `K2LongParameter.Remaining65`. La prueba de una transferencia
usa `C(X(U))` como antecedente y conserva $Y(U)=27U+20$ como original.
La fila D2 consume exactamente tres instancias de `LowResidual0`.

## Prueba exacta

Escribimos $X(u)=3u+2$, $Y(u)=27u+20$ y
$\mathrm{Transfer}(u)\equiv C(X(u))\Rightarrow C(Y(u))$.
La entrada D2 es $N=151+20736h$. Al buscar un original con $Y(U)=8N$
se obtiene $U=44+6144h$. La condición $U\equiv65\pmod{81}$ equivale
a $h\equiv5\pmod{27}$. Por tanto, para $h=5+27m$,

$$
U=30764+165888m=308+324(94+512m),\qquad
Y(U)=830648+4478976m.
$$

`rankOne65Eligible` da rango diádico uno y `Eligible65` por esa
representación. Toda la progresión tiene $U\equiv4\pmod8$. Las
progresiones previamente retiradas de K2, D12 y la familia larga tienen
índice $0\pmod8$. Para la última, `family_iff_parameter` identifica la
clase histórica $t\equiv3293\pmod{4096}$ con la progresión de
`K2LongLowResidual.U`.
[VecinosResiduals.lean](../../lean/VecinosResiduals.lean) · [K2LongParameter.lean](../../lean/K2LongParameter.lean)

La palabra de tres $P$ es el caso `power_control` de la tabla. El
código 334 usa la palabra 14 y cinco pasos pares finales. La evaluación
parte de $N$ y reduce el extremo bruto $16(N+1)$ a
$Z=(N+1)/2=76+10368h$. El catálogo elige el código 3 como su testigo
de cobertura para el residuo 151. Esta ronda consume el código 334,
que es el que contiene las tres transferencias de `Row151`.
[CoberturaD2RestOneTable.lean](../../lean/CoberturaD2RestOneTable.lean)

| Salto en la palabra | Índice $v=3k+1$ | $Y(v)$ | $X(v)$ | Factorización de $v+2$ | $v\bmod4$ | $(v+1)\bmod8192$ |
|---|---:|---:|---:|---|---:|---:|
| $P_1$ | $1078+147456h$ | $29126+3981312h$ | $3236+442368h$ | $2^3(135+18432h)$ | 2 | 1079 |
| $P_2$ | $12967+1769472h$ | $350129+47775744h$ | $38903+5308416h$ | $2^0(12969+1769472h)$ | 3 | 4776 |
| $P_3$ | $17290+2359296h$ | $466850+63700992h$ | $51872+7077888h$ | $2^2(4323+589824h)$ | 2 | 907 |

Los cocientes de $v+2$ son impares y los rangos $3,0,2$ son menores
que 14. Los tres $v+1$ valen $2\pmod3$. La última columna descarta la
reserva 8192. Las fases $2,3,2\pmod4$ descartan las dos formas de
`NeighborGuard`, que sólo admiten residuos 0 y 1. En el recorrido
escrito, $P$ pasa de $Y(v)$ a $X(v)$. Al demostrar convergencia se
aplica la implicación de $C(X(v))$ a $C(Y(v))$.
[Definiciones de elegibilidad](../../lean/VecinosResiduals.lean) · [Orientación de la cadena](../../lean/CoberturaD2FiniteChain.lean)

### Libros físicos

Cada libro $(j,s,B)$ satisface $2^j\,\mathrm{destino}=3^s\,\mathrm{fuente}+B$.
$j$ cuenta pasos abreviados y $s$ cuenta los impares, de modo que
$j+s$ da el reloj ordinario. Las palabras de esta tabla avanzan
físicamente desde su propia fuente. Se conserva el aditivo de cada una.

| Fuente | Destino | Palabra | $(j,s,B)$ | Reloj ordinario |
|---|---|---|---|---:|
| $Y(U)$ | $N$ | `EEE` | $(3,0,0)$ | 3 |
| $N$ | $512+69984h$ | `OOO` | $(3,3,19)$ | 6 |
| $Y(v_1)$ | $512+69984h$ | `EOOEEEEEE` | $(9,2,10)$ | 11 |
| $X(v_1)$ | $4616+629856h$ | `EEOEOOOOO` | $(9,6,4348)$ | 15 |
| $Y(v_2)$ | $4616+629856h$ | `OEOEEEOEEEE` | $(11,3,85)$ | 14 |
| $X(v_2)$ | $36929+5038848h$ | `OOOEEOEO` | $(8,5,395)$ | 13 |
| $Y(v_3)$ | $36929+5038848h$ | `EOEOEEOOEE` | $(10,4,446)$ | 14 |
| $X(v_3)$ | $Z$ | `EEEEEOEEEEE` | $(11,1,32)$ | 12 |
| $X(U)$ | $Z$ | `EOOE` | $(4,2,10)$ | 6 |

En particular, $X(U)=92294+497664m$ y $Z=51916+279936m$. La
palabra `EOOE` está fijada por $X(U)\equiv6\pmod{16}$ y cumple
$16Z=9X(U)+10$. Así se obtiene $C(Z)$ desde el antecedente
$C(X(U))$. Se transporta desde $Z$ a $X(v_3)$, se aplica
`LowResidual0` en $v_3$, y se repite por los encuentros para $v_2$
y $v_1$. El primer encuentro da $C(N)$ y el libro `EEE` da
$C(Y(U))$. Los pasos $P$ son implicaciones con contribución cero al reloj y al aditivo.
[Libros de la fila 151](../../lean/CoberturaD2FiniteChain.lean)

El precio exacto es $0<Z<N<Y(U)<Y(v_i)$ para cada $i$. En
particular, los tres índices que se consumen son mayores que $U$.
La premisa global `LowResidual0` permite instanciarlos por rango
y elegibilidad. Una premisa restringida a $v<U$, como la de
`K2LongLowResidual.transferLocal` para su propia familia, deja fuera
los tres saltos de esta fila. El precio de $Z$ se verifica por
separado y la convergencia de $Z$ procede del libro físico de
$X(U)$.
[Hipótesis local de la familia larga](../../lean/K2LongLowResidual.lean)

## Lean

`transfer_family` prueba el enunciado usando los siete libros de la
fila 151 y los dos nuevos libros desde $X(U)$ y $Y(U)$. Las
declaraciones `row_indices`, `prices`, `eligible_family` y
`disjoint_previous` fijan las comprobaciones por separado. Pasaron la
compilación del módulo nuevo y la auditoría por importación separada.
Las 721 huellas de archivos padres coincidieron antes y después.
[D2Row151LowResidual.lean](../../lean/D2Row151LowResidual.lean) · Auditoría por importación separada · Recibo

## Pregunta abierta y próxima obligación

Incorporar esta progresión al complemento de `K2LongParameter.Remaining65`.
Bajo `LowResidual0`, `transfer_family` descarga su rama. Siguen
pendientes `LowResidual0` y la transferencia en el complemento
que conserva las tres exclusiones previas.

El cambio de foco fue seguir primero la disponibilidad de los tres
índices y luego buscar el encuentro desde $X(U)$ hacia $Z$.
Se revisó una sola fila. El intento de elevar el original con 21
divisiones daba $U\equiv1\pmod3$ y quedaba fuera de
`Eligible65`. La entrada de tres divisiones conserva la clase 65
y permite usar la hipótesis global disponible.
