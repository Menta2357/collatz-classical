# RELEVO COLLATZ · D2, fila 379

11 de diciembre de 2026.

## Enunciado comprobado

Para todo $m\ge0$, el índice $U=100100+2654208m$ cumple
`LowRank` y `Eligible65` y pertenece al dominio del complemento
de `Base65FiveResidual.Remaining65`. Bajo `LowResidual0` se obtiene
`Transfer U`. Bastan las dos instancias elegibles de índices menores
que $U$ que consume la palabra de dos $P$ de `CoberturaD2Row379`.

## Prueba exacta

Se fijó una sola forma afín. Para $N=379+20736h$ se buscó una
entrada de divisiones pares desde el original $Y(U)=27U+20$.
Como $N\equiv1\pmod{27}$ y $2^7\equiv20\pmod{27}$, se fijó
$Y(U)=2^7N$. Esto da $U=1796+98304h$. La condición
$U\equiv65\pmod{81}$ equivale a $h\equiv1\pmod{27}$. Con
$h=1+27m$ se obtiene $U=100100+2654208m=308+324(308+8192m)$.
Por `rankOne65Eligible`, su rango es uno y cumple `Eligible65`.

Los cuatro primeros índices excluidos por `Base65FiveResidual`
son $0\pmod8$ y $U\equiv4\pmod8$. Para la clase larga se usa
`K2LongParameter.family_iff_parameter` para pasar de la clase histórica
a la progresión de índices. La quinta exclusión, fila 151, tiene
residuo $30764\pmod{165888}$, frente a $100100\pmod{165888}$
para la fila 379.
[Complemento de cinco familias](../../../lean/Base65FiveResidual.lean#L21) · [K2LongParameter.lean](../../../lean/K2LongParameter.lean)

La cadena fijada es `O e^6 P EOOOEOOOEE P` de `CoberturaD2Row379`.
El primer bloque llega al encuentro $A=569+31104h$. Aquí
`e` indica recorrer al revés un paso par. El certificado de
cobertura general del residuo 379 usa el código 55. La prueba
de esta ronda consume la cadena anterior de dos transferencias.
[Cadena y recorridos padres](../../../lean/CoberturaD2Row379.lean)

| Salto | $k$ | Índice $v=3k+1$ | $Y(v)$ | $X(v)$ | $v+2$ |
|---|---:|---:|---:|---:|---|
| $P_1$ | $449+24576h$ | $1348+73728h$ | $36416+1990656h$ | $4046+221184h$ | $2(675+36864h)$ |
| $P_2$ | $35+1944h$ | $106+5832h$ | $2882+157464h$ | $320+17496h$ | $4(27+1458h)$ |

Los cocientes de $v+2$ son impares y los rangos son 1 y 2.
En ambos saltos $v+1\equiv2\pmod3$. Sus residuos módulo 8
son 5 y 3 respectivamente, lo que descarta la divisibilidad por
8192. Para $v_1=4a$ se tiene $a=337+18432h$. Entonces
$9a+1=2(1517+82944h)$ tiene valoración 1. La primera alternativa
de `NeighborGuard` fuerza su parámetro $k_g=0$ y
$c=1517+82944h\equiv5\pmod8$, incompatible con la fase
requerida $3^{k_g}c\equiv1\pmod8$.
La segunda alternativa exige $v\equiv1\pmod4$. En $v_2\equiv2\pmod4$
quedan excluidas ambas alternativas.

El orden local se verifica sobre el mismo $U$ por
$U-v_1=448+24576h$ y $U-v_2=1690+92472h$. Al ser $Y$ creciente,
también $Y(v_i)<Y(U)$. Si $Z=X(v_2)$, el precio del extremo
es $0<Z<N<Y(U)$, con $N-Z=59+3240h$.

### Contraste físico y relojes

Se contrastó la palabra de 12 pasos desde el antecedente $X(U)$
contra el extremo fijado $Z$. Con $h=1+27m$ se tiene
$X(U)=300302+2^{12}(1944m)$ y $Z=17816+3^5(1944m)$. El representante
$300302$ llega a $17816$ por `EOOOEOEEEOEE`. La pendiente de
$X(U)$ es múltiplo de $2^{12}$, lo que fija las doce paridades para
todo $m$. El libro verifica $2^{12} Z=3^5X(U)+950$.

En cada libro $(j,s,B)$, $j$ cuenta pasos abreviados,
$s$ cuenta los impares, $j+s$ es el reloj ordinario y
$2^j\,\mathrm{destino}=3^s\,\mathrm{fuente}+B$.

| Fuente | Destino | Palabra física | $(j,s,B)$ | Reloj ordinario |
|---|---|---|---|---:|
| $Y(U)$ | $N$ | `EEEEEEE` | $(7,0,0)$ | 7 |
| $N$ | $A$ | `O` | $(1,1,1)$ | 2 |
| $Y(v_1)$ | $A$ | `EEEEEE` | $(6,0,0)$ | 6 |
| $X(v_1)$ | $Y(v_2)$ | `EOOOEOOOEE` | $(10,6,1634)$ | 16 |
| $X(U)$ | $Z$ | `EOOOEOEEEOEE` | $(12,5,950)$ | 17 |

El antecedente $C(X(U))$ da $C(Z)$ por el último libro. Cada
$P$ lleva la obligación escrita de $Y(v)$ a $X(v)$ y se consume
en la dirección de la implicación $C(X(v))\Rightarrow C(Y(v))$.
Se aplica primero $P_2$, se recupera $C(X(v_1))$ por el tercer
recorrido de la cadena, se aplica $P_1$ y se obtiene $C(N)$ por el
encuentro en $A$. Al final se obtiene $C(Y(U))$ por el libro de
entrada. Cada $P$ aporta cero al reloj físico y al aditivo.

## Lean

`transfer_local` explicita el orden $v<U$ y `transfer_family`
instancia sus dos premisas con `LowResidual0`. La hoja nueva
comprueba la pertenencia al complemento, las cinco disjunciones,
la elegibilidad de ambos saltos, el precio y los dos libros del
original. La compilación pasó y la auditoría por importación separada
pasó al ampliar su tiempo de espera. Las 737 huellas de archivos padres
coincidieron. [D2Row379LowResidual.lean](../../../lean/D2Row379LowResidual.lean) · Auditoría · Recibo

## Próxima obligación

Añadir la exclusión de la fila 379 al complemento integrado de
Base65 y descargar esa rama mediante `transfer_family`.
`restOne` sigue como obligación global de la tabla D2. También
siguen abiertos el residual de Base0 y el complemento resultante
de Base65.
