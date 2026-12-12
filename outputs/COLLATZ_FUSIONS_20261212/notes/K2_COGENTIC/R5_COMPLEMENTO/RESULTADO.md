# RELEVO COLLATZ · complemento de DoubleShadow46 con \(r=5\)

**Enunciado comprobado.** Para todo \(t\equiv5341\pmod{524288}\), `LowResidual0` implica `Transfer (Base65K2.originalIndex t)`. Esta es la fase \(g\equiv245\pmod{256}\). Queda fuera de las cinco exclusiones de Base65 y de la fila D2 379. La transferencia usa dos índices admisibles estrictamente menores que el original. [Hoja Lean](../../../lean/K2DoubleShadow46R5Complement.lean)

## Clasificación exacta

La condición \(r=5\) equivale a \(x(a)+1\equiv32\pmod{64}\). Como \(x(a)+1\equiv23+51a\pmod{64}\) y \(51^{-1}\equiv59\pmod{64}\), se obtiene
\[
a=19+64h,\qquad
q=6358958281+20920706406h,\qquad g=27q,\qquad h\in\mathbb N.
\]
El original queda fijado por \(t=1245+4096h\) y \(Y(\operatorname{originalIndex}(t))=y(a)\), con
\[
U(h)=713769989240+2348273369088h
     =308+324(2202993793+7247757312h).
\]
Esta última forma certifica rango uno y `Eligible65`.

Los cortes después de \(O^5\) desde \(x\) y \(E^5\) desde \(27x-5=32(27q-1)\) dan \(9g-1\) y \(g-1\). Quedan exactamente las siguientes dos salidas físicas de dos pasos. La fórmula \(g\equiv51+194h\pmod{256}\) da una biyección entre \(h\bmod128\) y las 128 fases impares porque \(\gcd(97,128)=1\).

| Guarda | Sufijo en ambos brazos | Salidas desde \(m(a)\) y desde \(Y(U)\) | Libro desde \(m(a)\) | Libro desde \(Y(U)\) |
|---|---|---|---:|---:|
| \(h\) par, \(g\equiv3\pmod4\) | `EO` | \(9Z+2,\ Z=(3g-1)/4\) | \((15,7,225088)\) | \((31,15,1214816620)\) |
| \(h\) impar, \(g\equiv1\pmod4\) | `EE` | \(9Z+2,\ Z=(g-1)/4\) | \((15,6,69568)\) | \((31,14,47024932)\) |

El libro \((n,o,c)\) registra pasos abreviados, pasos impares y aditivo. El reloj ordinario es \(n+o\). En cada fila el terminal satisface \(2^n\cdot\mathrm{destino}=3^o\cdot\mathrm{fuente}+c\). Estos libros son los del productor desde los orígenes históricos hasta el corte normalizado. [Prefijos de Nexo](../../../lean/K2DoubleShadow46.lean)

## Seis exclusiones

En la imagen de \(r=5\), D12 equivale exactamente a \(h\equiv0\pmod8\) y la fase 185 integrada equivale a \(h\equiv35\pmod{128}\). La fase 147 ya pertenece al primer grupo. Las otras cuatro exclusiones quedan fuera de toda la imagen por los residuos disjuntos de la tabla.

| Exclusión | Módulo común | Residuo de \(U(h)\) | Residuo excluido |
|---|---:|---:|---:|
| K2Transfer16 | 2348273369088 | 713769989240 | 9173316728 |
| Fuente larga | 2348273369088 | 713769989240 | 1887906673784 |
| D2 fila 151 | 165888 | 42104 | 30764 |
| D2 fila 379 | 2654208 | 373880 | 100100 |

Así, la guarda completa de supervivencia es \(h\not\equiv0\pmod8\) y \(h\not\equiv35\pmod{128}\). Equivale a \(g\not\equiv3\pmod{16}\) y \(g\not\equiv185\pmod{256}\). Sobreviven 48 fases con sufijo `EO` y 63 con sufijo `EE`. La primera en orden de \(h\) es \(h=1+128s\). Su fase es 245 y sus etiquetas son
\[
t=5341+524288s,\qquad U=3062043358328+300578991243264s.
\]
[Cinco exclusiones](../../../lean/Base65FiveResidual.lean) · [Fila 379](../../../lean/D2Row379LowResidual.lean)

## Puente para la fase 245

Se usaron los índices
\[
p=574133129686+56358560858112s,\qquad
v=2906548969038+285315214344192s.
\]
Se tiene \(p<U\) y \(v<U\). Sus rangos son 3 y 4. Ambos índices son \(2\pmod4\), de modo que evitan las dos guardas vecinas y el múltiplo de 8192 en \(i+1\). Los residuos de \(p+1\) y \(v+1\) módulo 3 son 2 y 1, respectivamente. El encuentro es \(F=3678601038941+361102068154368s\).

| Recorrido físico | Palabra | Libro \((n,o,c)\) | Reloj ordinario |
|---|---|---:|---:|
| \(X(U)\to X(p)\) | `EOEE` | \((4,1,2)\) | 5 |
| \(Y(p)\to F\) | `EOOEEOOOEE` | \((10,5,878)\) | 15 |
| \(X(v)\to F\) | `EEOOEO` | \((6,3,92)\) | 9 |
| \(Y(U)\to Y(v)\) | `EEOOOOEO` | \((8,5,908)\) | 13 |

De \(C(X(U))\) se obtiene \(C(X(p))\) y se aplica `Transfer p`. El encuentro de \(Y(p)\) y \(X(v)\) permite recuperar \(C(X(v))\) con sus relojes respectivos de 10 y 6. `Transfer v` da \(C(Y(v))\), que devuelve \(C(Y(U))\) por el reloj 8 del original. Las transferencias aportan las dos implicaciones de `LowResidual0`. Los cuatro libros registran los pasos físicos.

## Evidencia y próxima obligación

El contraste de De Bono fijó las salidas por paridad, resolvió las exclusiones por congruencias y llevó a la búsqueda una sola clase superviviente. La búsqueda propuso el puente. La prueba en papel verifica las paridades, los términos aditivos y los levantamientos afines. El cálculo de contraste enumeró los 128 residuos y reprodujo los ocho libros por inversión. `exactR5` y `outsideSix_iff` comprueban en Lean las guardas completas. `evenExit` y `oddExit` comprueban los dos libros del corte en cada rama. `transferOfSmaller` certifica el consumo estricto y `transferOfParameter` conserva la premisa `LowResidual0`. Lean 4.21.0 compiló la hoja. La importación independiente pasó y los 727 archivos del manifiesto y los cinco padres adicionales cotejados conservaron sus hashes. Auditoría de importación · Recibo

La siguiente obligación es incorporar la fila 379 y la fase 245 al complemento integrado. Permanecen 110 fases de este productor sin puente certificado en esta ronda. Los residuales de Base65 y Base0 siguen abiertos.

**Límites del resultado.** `NO_DENSITY_THEOREM`, `NO_RHO_CERTIFICATE`, `NO_ALMOST_ALL`, `NO_GLOBAL_COLLATZ_CLAIM`.
