# RELEVO COLLATZ · BLOQUEADO en el rango caro

## Objetivo y dominio

Se estudia sólo `b(s)=550307960976+4052555153018976267s` de
`Base0Reserve14Alternative2`, con precio original
`W(s)=w(t(q(s)))=22544421386236+166020696663385964544s` y
`q(s)=2+2^24s`. Se exige `ν₂(b(s)+2)≥14`, la misma
`LocalIH (t(q(s)))` y los libros físicos del productor. La excepción de
reserva de Nexo `s≡6317 (mod 8192)` es disjunta del dominio aquí tratado.

## Hechos exactos (blanco) y prueba en papel (amarillo)

Como el coeficiente de `s` en `b(s)+2` es impar, las congruencias tienen una
única solución en cada potencia de dos:

* `ν₂(b(s)+2)≥14 ⇔ s≡1290 (mod 16384)`;
* `ν₂(b(s)+2)≥19 ⇔ s≡328970 (mod 524288)`.

Por tanto, el complemento de la segunda clase dentro de la primera es
**toda** la subfamilia de rango 14 a 18. Es no vacía (`s=1290`) y está
disjunta de `s≡6317 (mod 8192)`, pues aquí `s≡1290 (mod 8192)`.

Escribiendo `B=b(s)+2=2^(14+k)d`, con `d` impar, `k≥0`, se tiene
`b(s)=VecinosRank.index k d`. Para sus auxiliares `f=firstAux k d` y
`g=secondAux k d`, las identidades exactas son

`2^k(f+6)=6·3^k B`, `2048(g+2)=2187B`,

`W−40B=532102947116+3918490542626913864s>0`,

`41B−W=18205013862+134064610392062403s>0`.

Si `0≤k≤4`, entonces `f+6≤(243/8)B<40B<W`; también `g<W`.
`VecinosRank.auxiliaryRanks` da rangos exactos 2 y `3+k<14`, y
`VecinosResiduals.auxiliariesEligible0` da `Eligible0` para ambos. La misma
`LocalIH (t(q(s)))` paga `Transfer f` y `Transfer g`. Luego
`VecinosRank.transferOfAuxiliaries` da `Transfer(b(s))`, y
`Base0Reserve14Alternative2.transfer_of_b` devuelve
`Transfer(W(s))`. Ésta es una regla completa, condicionada a la misma
`LocalIH`, para la subfamilia indicada; no está formalizada en esta ronda.

Los encuentros de VecinosRank conservan los siguientes libros. Desde
`X(b)` se llega al estado de `X(f)` con relojes `14+k` y `15`; desde
`Y(f)` se llega al estado de `X(g)` con relojes `15` y `3+k`; y
`orbit(Y(b),11)=Y(g)`. Las cuentas `(impares, aditivo)` son,
respectivamente, `(12+k, 4·3^(12+k)−2^(14+k))` para `X(b)`,
`(11,2801584)` para `X(f)`, `(5,1738)` para `Y(f)`,
`(1+k,4·3^(1+k)−2^(3+k))` para `X(g)` y `(7,4726)` para `Y(b)`.
Para los dos libros variables, las entradas satisfacen
`X(b)+4=4·2^(12+k)·(3d)` y `X(g)+4=4·2^(1+k)·(6561d)`;
sus palabras son dos pares seguidos de `12+k` y `1+k` impares,
respectivamente, lo que da esos aditivos sin cambiar el reloj.
Los libros exteriores `Xa`, `Ya`, `Yv`, `cut` y `py` se invocan tal como
figuran en los padres; `transfer_of_b` mantiene el origen `W(s)`.

## Primer falsador y STOP (negro)

Si `k≥5`, entonces `f+6≥(729/16)B` mientras `W<41B`; de aquí
`f>W` para todo el dominio caro. El segundo auxiliar sigue siendo
pagable (`g<W`). Así, la aplicación directa de
`transferOfAuxiliaries` **no cabe bajo la `LocalIH` original** para
`s≡328970 (mod 524288)`.

El primer índice de esa clase es `s=328970`. Da `k=5`,
`W=54615828581376625177425916`,
`f=60742515692151808521633786` y
`f−W=6126687110775183344207870`. El contraste físico exacto de
`X(b(s))` y `Y(b(s))` hasta el reloj 444 no halló encuentro sincrónico;
en ese reloj están en `1` y `2`, con 224 y 227 pasos impares. Quedan en
fases opuestas del ciclo `1↔2`. Esto es un **diagnóstico finito del primer
caso**, no una refutación de otra fuente ni de una subfamilia diferente.

## Cambio de representación y decisión (verde y azul)

`PO1`: sustituir el auxiliar caro por un índice menor que `W` con dos
encuentros físicos hacia los terminales de `X(b)` y `Y(f)`. `PO2`: cambiar
el terminal antes de la racha de `12+k` impares de `X(b)` para buscar un
puente directo hacia `X(g)`. Ninguna PO es una premisa de la prueba.

**Decisión:** conservar el resultado en papel para `14≤ν₂(b+2)≤18` y
el `STOP` cuantificado para `ν₂(b+2)≥19`. Próxima obligación: un productor
uniforme para la clase `s≡328970 (mod 524288)` que entregue
`Transfer(b(s))` usando sólo fuentes `i<W(s)` con `LowRank i`,
`Eligible0 i`, y los dos libros físicos, o bien otra transición
demostrada que evite `Transfer f`. No se afirma cierre universal ni se
modificó Lean.
