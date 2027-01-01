# RELEVO COLLATZ · fases 183 y 121 de DoubleShadow46

**Enunciado comprobado.** Bajo `LowResidual0`, una misma regla de dos transferencias menores prueba `Transfer (Base65K2.originalIndex t)` para \(t\equiv9437\) o \(13533\pmod{524288}\). Son las dos clases completas \(h=2+128s\) y \(h=3+128s\), respectivamente. [Hoja Lean](../../../lean/K2DoubleShadow46R5Next.lean)

## Activación y disjunción

Para \(s\in\mathbb N\), las columnas \(a,q,t,U\) muestran los términos constantes. Las pendientes, en ese orden, son \(8192,\ 2677850419968,\ 524288,\ 300578991243264\).

| Clase de \(h\) | \(g\bmod256\) | \(a\) | \(q\) | \(t\) | \(U=\operatorname{originalIndex}(t)\) |
|---|---:|---:|---:|---:|---:|
| \(2+128s\) | 183 | 147 | 48200371093 | 9437 | 5410316727416 |
| \(3+128s\) | 121 | 211 | 69121077499 | 13533 | 7758590096504 |

En ambas clases, \(x(a)+1=32q\), \(q\) es impar, \(U\equiv308\pmod{324}\) y \(Y(U)=y(a)\). Esto fija \(r=5\), rango uno y `Eligible65`. Las dos clases satisfacen \(h\not\equiv0\pmod8\) y \(h\not\equiv35\pmod{128}\), el criterio exacto para quedar fuera de las seis exclusiones. La fase 245 exige \(h\equiv1\pmod{128}\). Las clases 2 y 3 son disjuntas entre sí por la inyectividad de \(U(h)=713769989240+2348273369088h\). [Clasificación de origen](../../../lean/K2DoubleShadow46R5Complement.lean)

Los libros históricos conservan las entradas \(m(a)\) y \(Y(U)\). El sufijo que normaliza ambos recorridos depende de \(g\bmod4\). Sus salidas son \(9Z+2\) desde \(m(a)\) y \(Z\) desde \(Y(U)\).

| Fase | Sufijo | \(Z\) | Libro desde \(m(a)\) | Libro desde \(Y(U)\) |
|---|---|---|---:|---:|
| 183 | `EO` | \(976057514633+54226471004352s\) | \((15,7,225088)\) | \((31,15,1214816620)\) |
| 121 | `EE` | \(466567273118+18075490334784s\) | \((15,6,69568)\) | \((31,14,47024932)\) |

## Regla común

Escribimos \(h=2+j\), donde \(j=128s\) para la fase 183 y \(j=1+128s\) para la fase 121. El contraste de De Bono fue expresar el puente a partir del mismo \(U\), antes del corte que distingue `EO` de `EE`. Se obtienen las mismas relaciones \(16p+8=3U\) y \(256v=243U+24\) en las dos clases.

\[
\begin{aligned}
U&=5410316727416+2348273369088j,\\
p&=1014434386390+440301256704j,\\
v&=5135574081102+2229025112064j,\\
F&=6499710946397+2821109907456j.
\end{aligned}
\]

Se tiene \(p<U\) y \(v<U\). Ambos son \(2\pmod4\), lo que descarta las dos guardas vecinas y la divisibilidad de \(i+1\) por 8192. Además, \(p+1\equiv2\pmod3\) y \(v+1\equiv1\pmod3\). Las factorizaciones
\[
p+2=8(126804298299+55037657088j),\qquad
v+2=16(320973380069+139314069504j)
\]
tienen cocientes impares y certifican los rangos 3 y 4. Los índices admiten las dos transferencias pedidas.

| Recorrido físico | Palabra en ambas fases | Libro \((n,o,c)\) | Pendiente de entrada dividida por \(2^n\) |
|---|---|---:|---:|
| \(X(U)\to X(p)\) | `EOEE` | \((4,1,2)\) | 440301256704 |
| \(Y(p)\to F\) | `EOOEEOOOEE` | \((10,5,878)\) | 11609505792 |
| \(X(v)\to F\) | `EEOOEO` | \((6,3,92)\) | 104485552128 |
| \(Y(U)\to Y(v)\) | `EEOOOOEO` | \((8,5,908)\) | 247669456896 |

En el libro \((n,o,c)\), \(n\) cuenta pasos abreviados, \(o\) cuenta pasos impares y \(c\) cumple \(2^n\cdot\mathrm{destino}=3^o\cdot\mathrm{entrada}+c\). El reloj ordinario es \(n+o\). Se verificaron las palabras y aditivos en \(j=0\) y \(j=1\) por recorrido directo y por inversión. El desplazamiento de entrada por \(2^n k\) fija las paridades y el aditivo y desplaza el destino por \(3^o k\). Las pendientes de la tabla dan el mismo encuentro \(F\) para los dos brazos intermedios.

Partiendo de \(C(X(U))\), el reloj 4 entrega \(C(X(p))\). Se usa `Transfer p` y se transporta la convergencia a \(F\) en 10 pasos. El reloj 6 desde \(X(v)\) recupera \(C(X(v))\). Se usa `Transfer v` y el reloj 8 del original devuelve \(C(Y(U))\).

## Lean y próxima obligación

`activation`, `original` y `disjoint` comprueban las guardas en origen. `historical183` y `historical121` reutilizan los libros compilados de los cortes de 15 y 31 pasos. `transferOfSmaller` explicita las dos aplicaciones estrictas y `transferOfParameter` mantiene la hipótesis `LowResidual0` para las dos progresiones. La importación independiente en Lean 4.21.0 aplicó el teorema a cada residuo de \(t\). Los 727 archivos del manifiesto y los seis padres adicionales cotejados conservaron sus hashes, incluida la fase 245 compilada. Auditoría de Lean · Recibo

La siguiente obligación es incorporar las fases 183 y 121 al complemento. El levantamiento de los cuatro libros está expresado en un solo parámetro \(j\), que permite formular una exclusión uniforme para el resto de \(r=5\) con la clasificación existente. Los residuales de Base65 y Base0 siguen abiertos.

**Límites del resultado.** `NO_DENSITY_THEOREM`, `NO_RHO_CERTIFICATE`, `NO_ALMOST_ALL`, `NO_GLOBAL_COLLATZ_CLAIM`.
