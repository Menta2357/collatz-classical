# Base0 reserva 15, testigo r=4

Guarda exacta: t=1178193516+2^190 j, j≥0; h=10, σ=3 y α=ν₂(v+1)=15.
El nuevo auxiliar es i=20104440207273+2^147·3^36 j. Se conserva el mismo
origen w(t), con X=3w+2 e Y=27w+20. Los dos últimos brazos llegan al
terminal K=616907+3^113 j en 147 pasos desde Y(i) y 178 desde Y(v).
El presupuesto lógico es Outside, no la convergencia de todos los menores.

La cadena usa cuatro obligaciones admissibles de Outside, de rangos
6, 1, 0 y 0: a→b→i para el pivote, y luego el consumidor 627+729t
para volver al Y exacto del origen. Los ocho libros, incluidas palabras
físicas y términos afines, constan en libros.json. verificar.py audita
las palabras en sentido inverso y las igualdades de interceptos y pendientes.

## Disjunción con OrdersNoReserve.Covered0 (comprobación en papel)

El parámetro t es único porque w es inyectiva. La valoración exacta de
B(t)+1 es 10 y fija d; G tiene fase σ=3 y fija el pivote. Así, en toda
la progresión, v≡−1 mod32768, v≡3 mod4 y (v+1)/8192≡228 mod512.
* La familia agregada por OrdersNoReserve exige 8192∤(v+1); aquí no se cumple.
* Admitted falla: el pivote no puede entrar en NeighborGuard (3 mod4);
  la opción baja exige 8192∤(v+1); la opción alta exige v≡−2 mod16384.
  La excepción de índice Vecinos también exige −2 mod16384 y la
  excepción de reserva exige (v+1)/8192≡319 mod512, no 228.
* FirstRupture y Reserve13 exigen (v+1)/8192 impar, aquí es múltiplo de 4.
* Reserve67 y Shadow32 tienen t≡3788396 mod2^26, contra 37342828.
* Gap7 y las progresiones Alternative2, 6317, Rango1418 y WholeQ
  están dentro de t≡37342828 mod2^27, contra 104451692.

Estas son las ramas del catálogo anterior; no se confunde su disjunción
en papel con un lema nuevo en Lean. La hoja de integración usa una unión y
preserva literalmente Remaining65, incluso sin exigir la disjunción como
premisa. El complemento de la progresión y ambos residuos globales siguen abiertos.
