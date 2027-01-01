# Fusiones Collatz del 11 de diciembre de 2026

## Base0, retirada de una familia completa

La nueva equivalencia es [CollatzResidualBase0WholeQ.convergence_iff_remaining](../../lean/CollatzResidualBase0WholeQ.lean).
Quedan dos obligaciones, `CollatzResidualBase0WholeQ.Remaining0` y
`CollatzResidualP2H0.Remaining65`. La segunda se conserva literalmente.

Se escribe \(C(x)\) para la llegada a 1 y
\(P(i)=(C(3i+2)\Rightarrow C(27i+20))\). Conservamos el índice original

\[
j=2+2^{24}s,\qquad t=37342828+2^{27}j,\qquad i=w(t)=63484+73728t,\quad s\ge0.
\]

El teorema `transfer` prueba \(P(i)\) bajo `Outside`. Esta hipótesis sólo
pide las transferencias elegibles de rango bajo que quedan fuera de la
clase \(63484\bmod 73728\). El nuevo residual aporta esas transferencias
directamente. No se ha probado que todas se cumplan sin hipótesis.

### Por qué se puede usar un auxiliar mayor

1. `support` comprueba que todas las exclusiones antiguas y las nuevas
   están en la clase de \(w\). Por tanto `outside` se deduce sin restaurar
   primero el residual anterior.
2. Desde un índice congruente con 2 módulo 4, `rank_route` usa los
   encuentros físicos de Vecinos. Si el rango \(\nu_2(i+2)=14+k\), ambos
   auxiliares siguen en 2 módulo 4 y los rangos bajan a 2 y \(3+k\).
   Al llegar a un rango menor que 14 se puede usar `Outside`. La
   justificación subsiste cuando uno de esos auxiliares supera \(w\).
3. La fuente habitual \(b(s)=550307960976+4052555153018976267s\)
   es múltiplo de 3. Se usa el encuentro de vecinos cuando procede,
   la hipótesis exterior en rango bajo o la inducción de rango. Si
   \(8192\mid b(s)+1\), se activa la [pareja de Nexo para 6317](../../lean/CollatzResidualBase06317.lean).
   Sus dos índices también quedan fuera de la clase de \(w\).
4. Se recupera el antecedente con los mismos prefijos físicos y los
   desplazamientos originales de 25, 12 y 13 pasos. La prueba establece
   una transferencia condicional, sin sustituir el origen ni suponer
   que el gasto del auxiliar cabe en la inducción local previa.

### Solapamientos y ganancia local

[WholeQGain.lean](../../lean/WholeQGain.lean) certifica la admisión y la equivalencia
exacta con el catálogo [Rango1418](../../lean/CollatzResidualBase0Rango1418.lean).
La siguiente cuenta aritmética se deduce de `old_iff`.

| Condición previa sobre s | Clases módulo 524288 |
|---|---:|
| 0 módulo 8 | 65.536 |
| 6317 módulo 8192 | 64 |
| 1290 módulo 16384 salvo 328970 módulo 524288 | 31 |
| Unión previa disjunta | 65.631 |
| Clases adicionales retiradas por WholeQ | 458.657 |

El lema `strict_gain` incluye toda la progresión \(s=328970+524288r\),
que estaba fuera del catálogo. La cuenta mide sólo este parámetro.
No se deduce el cierre de Base0, Base65, D2 ni la conjetura.

## Resultados coordinados

| Responsable y fusión | Resultado verificable y límite |
|---|---|
| Nexo, Vecinos y Lean urgente 701 | Nexo encontró las dos fuentes de 6317. Lean incorporó Alternative2, 6317 y rangos 14–18. WholeQ las conserva. |
| Vecinos y rango | [El presupuesto anterior falla desde 19](../BASE0_VECINOS_RANK/RELEVO.md). WholeQ sustituye ese argumento en la equivalencia. |
| Escape, Cogentic y Profundidad adaptativa | [Q81](../Q81/INTEGRACION_PAREJA_DEFICIENTE/RESULTADO.md), cuarta familia disjunta. Para \(k=323585+2^{19}h\), \(0<m<N\) y \(T^{100}(N)=T(m)\). Libros separados. La fuente vale 25 módulo 27, sin enlace directo a D2. |
| Terras y Weaver | [Reloj 249/157](../Terras/RESULTADO_TERRAS92_CLOCK249157.md) certificado en Lean con 92 rachas, premisas heredadas y primer cruce físico. Falta agotar los demás relojes. |
| K2 y Vecinos | En la reserva 25, \(s=8+2^{23}z\), se descartan los relojes comunes hasta 19 para el par estudiado. Falta conectar \(A\) con \(X(e)\). |
| D2 y Cobertura | [Fila 615](../D2_COBERTURA/ROW615_MIXTO_ITERACION/RESULTADO.md), 466 reducciones consecutivas en papel. El otro brazo exige más pasos impares. Sigue pendiente `restOne`. |
| Cogentic y 701/937 | Los diez cortes etiquetados del prefijo auxiliar hasta 108 fallan por precio en el caso A7–S1. Sigue pendiente enlazar el origen con la inducción de etiquetas. |
| Monks, Ansari y Angeltveit | [El desfase varía de 22 a 37](../MONKS_ANSARI/CONTRASTE_P17/INVARIANTE_PROFUNDIDAD/RELEVO.md). Se descarta la invariancia para esos dos prefijos. |
| Tao, Lau y R20/R21 | [Se separan los primeros encuentros](../TAO_LAU/FRANJA_SEIS/COALESCENCIA/RELEVO_COLLATZ.md). Faltan los tardíos y los tiempos de espera. |
| Banthia y F5 | [Conteo por quintos](../TAO_LAU/BANTHIA/RESULTADO.md) certificado condicionalmente. La aplicación de la cota externa y la sumación de Abel se documentan en papel. Una constante positiva deja abierto el defecto que debe tender a cero. |

## Verificación y continuidad

Se verificaron la equivalencia y el solapamiento
por importaciones independientes con Lean 4.21. Se conservaron
115 objetos locales. Las declaraciones auditadas usan
como máximo `propext`, `Classical.choice` y `Quot.sound`.

La siguiente prueba propuesta es extender la separación por congruencias
a los órdenes 10–12 en los que \(8192\nmid v+1\). Para cada dependencia
se debe justificar su posición respecto a la clase excluida y demostrar
la disminución estricta del rango en cada llamada recursiva. Cambiar
la clase excluida exige volver a comprobar `support`.
