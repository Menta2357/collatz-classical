# Base0 × Vecinos: dos transferencias exteriores en la primera reserva larga

**Estado:** STOP de esta ruta acotada; cálculo en papel y diagnóstico físico exacto, sin Lean nuevo.

## Objetivo y fuentes

El origen histórico permanece `w(t)`, con `h=10`, `σ=3` y
`v+1=2^α e`, `α≥15`, `e` impar. Se busca
`P(v): C(X(v))→C(Y(v))` usando `Outside` de
`CollatzResidualBase0WholeQ` a través de la equivalencia vigente
`CollatzResidualBase0OrdersNoReserve`. Se toman como premisas de papel
los libros de sombras de Nexo hasta `A=U−19` y `B=U−5`, donde
`U=3^12·2^(α−14)e`; no se repiten ni se atribuyen al origen `U`.

## Dos fuentes diseñadas antes del enlace central

La primera fuente es `I=2U/9−5=2^(α−13)·3^10e−5`. Su libro físico es
`X(I) --O; reloj 1, impares 1, aditivo 1--> A`.
`I+2` es impar, `I%4=3`, `(I+1)%3=2`, y `I%73728≠63484`.
Queda por excluir `8192∣I+1` en cada cilindro escogido.

Para el segundo brazo se tomó el prefijo físico `B --OEEOOEO--> Y(J)`.
Tiene reloj 7, impares 4 y aditivo 211, y fuerza
`J=(3U−102)/128`, `X(J)=(9U−50)/128`. La primera preimagen
`Y(J) --OE--> B` de reloj 2 daría `J=4U/81−1`, pero
`3∣J+1`, así que no puede usar `Outside`. En el prefijo de reloj 7,
`J` sí puede ser admisible para `α=15`.

**Límite paramétrico:** si `α≥16`, entonces `4∣U`, de modo que
`3U−102≡2 (mod 4)`. El `J` de reloj 7 no es entero. Este segundo
brazo no produce una regla para todo `α≥15`.

## Un contraste nuevo en `α=15`

La historia exacta es
`t(r)=104451692+2^28r`, `e(r)=11166689+28697814r`.
La condición de integridad de `J` exige `e≡33 (mod 64)`.
Para cambiar la paridad de `X(J)` respecto del falsador anterior,
se fijó `e≡33 (mod 128)`, cuyo primer parámetro histórico es `r=32`.
Aquí

* `t=8694386284`, `e=929496737`, `U=987945350816034`,
  `w(t)=641019712010236`;
* `I=219543411292447`, `J=23154969159750`, ambos positivos y
  menores que el mismo `w(t)`;
* `I`: rango 0, `(I+1)%3=2`, `(I+1)%8192=6432`, `I%4=3`,
  `I%73728=39199`;
* `J`: rango 3, `(J+1)%3=1`, `(J+1)%8192=2119`, `J%4=2`,
  `J%73728=2118`.

Así, `Outside` pagaría `P(I)` y `P(J)` sin usar `LowResidual0`
global ni desplazar el origen. Este pago procede del residual fuera del
soporte histórico; no consume ni altera la inducción local del productor
original. Los libros externos nuevos están activos:
`X(I) --O--> A`, y `B --OEEOOEO--> Y(J)`.

## Filtro de pendiente y primer fallo físico

El enlace central requerido es entre `Y(I)=6U−115` y
`X(J)=(9U−50)/128`. Si sus libros tienen relojes `p,q` y cuentas
impares `o_L,o_R`, la igualdad afín en cualquier subprogresión
exige **antes de mirar paridades** `p=q+8` y `o_R=o_L−1`.

En `r=32`, el contraste exacto de esas dos órbitas no encuentra
igualdad para `0≤q<199`. En `q=199`, `p=207`, la primera vez que
ambas han entrado en `1↔2`, los estados son **2 y 1**, con
`o_L=98`, `o_R=88`. Desde allí permanecen en fases opuestas
al avanzar con el mismo desfase de 8 relojes. Por tanto, este par
de fuentes no tiene un libro central afín que contenga `r=32`;
la primera ruptura es el **terminal físico** del enlace central.
La comprobación de los 199 cortes es un diagnóstico finito exacto,
no un teorema Lean ni un STOP para otras subprogresiones.

## Decisión y obligación

Se conserva el diseño de dos `P` exteriores y el filtro
`p=q+8, o_R=o_L−1` como piezas reutilizables. La siguiente prueba
debe cambiar `J` o elegir otro cilindro histórico `α=15` con ambos
índices admitidos, y aportar un libro central con terminal común,
paridades y aditivos separados. El límite `α≥16` exige además otra
segunda fuente. No se toca Base65 ni se afirma cierre universal.
