# RELEVO COLLATZ

## Enunciado comprobado

Para todo \(s\in\mathbb N\), sea \(t=144605+524288s\) y sea \(U=\operatorname{originalIndex}(t)\). Bajo `LowResidual0` se obtiene `Transfer U`, es decir, \(C(X(U))\Rightarrow C(Y(U))\) con \(X(i)=3i+2\) e \(Y(i)=27i+20\). Basta la transferencia en el índice
\[
p=3278891782467+11888133931008s<U=82903337907320+300578991243264s.
\]
El índice \(U\) tiene rango diádico uno, cumple `Eligible65` y queda fuera de las tres clases retiradas. El nuevo índice fuente \(p\) tiene rango cero, cumple `Eligible0` y queda por debajo de la fuente histórica. [Teorema Lean](../../lean/K2DoubleShadow46R5.lean)

## Alcance exacto de la interfaz

El primer bloqueo de la interfaz de Nexo está en su activación. Como \(x(a)+1\equiv23+51a\pmod{64}\), la hipótesis \(r\ge 6\) fuerza \(a\equiv51\pmod{64}\) y \(t=29+64a\equiv3293\pmod{4096}\). El índice histórico \(v=(m-20)/27\equiv74\pmod{81}\) también queda fuera de ambas elegibilidades residuales.

El mismo encuentro físico admite \(r=5\). Con \(x+1=32q\), los cinco pasos impares desde \(x\) llegan a \(243q-1\). Dado que \(27x-5=32(27q-1)\), los cinco pasos pares del otro brazo llegan a \(27q-1\). Por tanto, en la fase \(g=27q\equiv185\pmod{256}\) se vuelven a obtener \(9g-1\) y \(g-1\) desde los prefijos históricos. Dos pasos pares en cada brazo, seguidos de la fila 46, llevan al mismo terminal.

Como \(27^{-1}\equiv19\pmod{256}\) y \(10460353203^{-1}\equiv3195\pmod{8192}\), esa fase equivale a \(q\equiv187\pmod{256}\) y \(a=2259+8192s\). En toda la clase \(q=738583682491+2677850419968s\) es impar y
\[
F=20+27\frac{27q-185}{256}=2103232439594+7625597484987s.
\]
La otra fase de \(r=5\), \(g\equiv147\pmod{256}\), da \(a\equiv3091\pmod{8192}\) y cae en D12 por \(t\equiv1245\pmod{32768}\). Para \(r\le4\) y \(q\) impar, \(\nu_2(27x-5)=r\), de modo que el mismo tramo de cinco pasos pares se interrumpe antes de tiempo. [Interfaz de Nexo](../../lean/K2DoubleShadow46.lean) · Auditoría Low65

## Prueba exacta

El original se identifica mediante \(Y(\operatorname{originalIndex}(t))=10094780+15479341056t=y(a)\). Además, \(U=308+324(255874499713+927712935936s)\), de modo que se aplica `rankOne65Eligible`. Para descartar las tres intersecciones en los índices basta comparar los residuos de \(U\) con las semillas retiradas módulo el paso de cada progresión. El coeficiente de \(s\) en \(U\) es múltiplo de los tres pasos.

| Clase retirada | Paso | Residuo de \(U\) | Semilla retirada |
|---|---:|---:|---:|
| K2Transfer16 | 37572373905408 | 7758590096504 | 9173316728 |
| D12 | 18786186952704 | 7758590096504 | 713769989240 |
| \(t\equiv3293\pmod{4096}\) | 2348273369088 | 713769989240 | 1887906673784 |

Se tiene \(p\equiv3\pmod{24}\). Entonces \(p+2\) es impar, \(p+1\equiv1\pmod3\), \(p+1\equiv4\pmod8\) y \(p\equiv3\pmod4\) evita ambas guardas vecinas. El precio se conserva como \(Y(U)=y(a)\), con \(Y(p)<m(a)<Y(U)\).

| Recorrido físico | Palabra | Libro \((n,o,c)\) | Incremento de entrada dividido por \(2^n\) |
|---|---|---:|---:|
| \(m(a)\to F\) | `EEEEEEOEOOOOOEEEEEEEO` | \((21,7,1257280)\) | \(3486784401s\) |
| \(Y(U)\to F\) | `EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEEEOOOEE` | \((37,17,82874051788)\) | \(59049s\) |
| \(X(U)\to X(p)\) | `EOEEEEOEOEO` | \((11,4,2422)\) | \(440301256704s\) |
| \(Y(p)\to F\) | `OEEEOOOEOOOOOOOEEEOEEEEOEE` | \((26,13,20434049)\) | \(4782969s\) |

En cada fila se verificaron las paridades en el representante \(s=0\) y la identidad \(2^n\cdot\mathrm{final}=3^o\cdot\mathrm{inicial}+c\). Sumar \(2^n k\) a la entrada preserva las \(n\) paridades y el aditivo y suma \(3^o k\) al terminal. Las cuatro filas quedan así demostradas para todo \(s\). Un segundo cálculo reprodujo las palabras por inversión de cada arista y recalculó \(c=\sum_{j:\,w_j=O}2^j3^{\#\,\mathrm{impares\ posteriores\ a}\,j}\), con pasos indexados desde cero.

De \(C(X(U))\) se obtiene \(C(X(p))\) en 11 pasos. La única transferencia auxiliar entrega \(C(Y(p))\), cuyo reloj hasta \(F\) es 26. El original llega a \(F\) con reloj 37, por lo que \(C(F)\) devuelve \(C(Y(U))\). Se conserva también el reloj histórico 21 desde \(m(a)\) hasta el mismo \(F\).

## Lean y próxima obligación

`exactParameter` identifica toda la clase física. `original`, `origin`, `disjoint` y `auxiliary` comprueban original, admisión, exclusiones y precio por índice. `pathM`, `pathY`, `pathX` y `pathAux` certifican los dos encuentros y los libros correspondientes. `transferOfSmaller` explicita el consumo estricto y `transferOfParameter` entrega `Transfer (Base65K2.originalIndex t)` bajo `LowResidual0` y \(t\equiv144605\pmod{524288}\). [Módulo Lean](../../lean/K2DoubleShadow46R5.lean)

Lean 4.21.0 compiló el módulo y una importación independiente confirmó las firmas y los axiomas. El teorema `transferOfParameter` depende de `propext` y `Quot.sound`. Se cotejaron los 311 archivos del manifiesto de dependencias con sus hashes. Auditoría de importación

La siguiente obligación es incorporar la progresión \(U(s)\) a la definición del complemento de `LowResidual65` y formular el nuevo residual. La demostración del complemento y la de `LowResidual0` siguen abiertas.

La ronda se acotó a dos cambios de representación. El primero fue usar el propio terminal como fuente elegible, ruta que aún requería activar su antecedente. El segundo fue buscar una fuente que recibiera el antecedente original y llegara al mismo encuentro. La búsqueda de candidatos sólo sirvió para proponer recorridos. La prueba de cada recorrido se hizo mediante aritmética exacta y levantamiento del cilindro. La ronda termina al verificar una clase completa fuera de las exclusiones.

**Límites del resultado.** `NO_DENSITY_THEOREM`, `NO_RHO_CERTIFICATE`, `NO_ALMOST_ALL`, `NO_GLOBAL_COLLATZ_CLAIM`.
