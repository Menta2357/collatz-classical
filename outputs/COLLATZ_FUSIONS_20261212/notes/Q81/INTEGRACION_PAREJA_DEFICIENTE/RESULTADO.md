# Q81 × pareja expansiva: cuarta familia

## Propiedad y objetos

La búsqueda exacta en `coordinated/COLLATZ_Q81_R5_DESCENT_20261205` no encontró un certificado previo de `k=323585+2^19h` ni del terminal dado. El padre congelado es `Q81R5PartitionDoubleRun.olean` (SHA256 en `RECIBO.json`). Su dependencia transitiva `Q81R5Capture123.olean` se recuperó del directorio de Nexo indicado por coordinación y se añadió **al final** de `LEAN_PATH`; tampoco se recompiló.

## Captura física

Para cada `h : Nat`, `Q81R5PairDeficient.lean` prueba que la palabra desde `Y(k)` es `(1,1,3,2,4,2,1,2,1)` y llega al mismo `V` con libro `(9,17,275707)`. `compile_word` valida las valoraciones físicas, no solo el libro. Compuesta con `Q81R5Historical.history (k h)`, da desde el mismo `N(k)` el libro `(99,155,1634598501096190611400583351005248748828937696539)`.

Se prueba `V=4m+1`, `0<m<N(k)` y `m` impar. Para el `a≥1` físico de `m`, el módulo construye el mismo terminal `z=step(m)=step(V)` y dos segmentos:

- `N(k) → z`: `(100,157+a,4949467429455162550395615204038130090851060981585)`;
- `m → z`: `(1,a,1)`.

Así queda probado `PaidMeeting (N(k))`. El precio es estricto para todo `h≥0`: `N(k)-m=13448820794026467380449437281475930062796258592+21790395511384842193280455001989906445911454410*h`.

## Integración

`Q81R5PartitionPair.lean` demuestra que esta clase pertenecía al `Q81R5PartitionDoubleRun.PendingLow` previo: los primeros pasos físicos `(1,1,3)` construyen exactamente `afterOne (b=1) (c=3)` desde el `Y` histórico. También demuestra disjunción de 123, cofactor 5 y doble racha, y extiende la partición con `CoveredPair k : k % 2^19 = 323585`. El nuevo `PendingLow` retiene el residual anterior excluyendo esta cuarta clase. La partición conserva el mismo `N`, `Q`, `Y`, reloj y aditivo históricos.

## Auditoría y límite

Ambos módulos nuevos compilaron con Lean 4.21.0 y `-j1`. `Audit.lean` los reimporta de sus objetos separados; `Audit.log` muestra que `paid`, `same_next`, `physical_pending`, `disjoint` y `partition` dependen solo de `propext`, `Classical.choice` y `Quot.sound`. `RECIBO.json` guarda las huellas SHA256 y comandos reproducibles. Ningún padre se recompiló.

El resultado corresponde a esta cuarta subfamilia y a la partición refinada. No se atribuye a D2 y no cierra Q81 global.
