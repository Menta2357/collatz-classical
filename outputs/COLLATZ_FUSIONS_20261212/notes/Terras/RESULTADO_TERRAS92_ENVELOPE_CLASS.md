# Terras × Weaver: clase paramétrica de relojes pagados en 92 rachas

## Veredicto

`PASS_SCOPED_NEW_CLASS`.

Se ha sustituido la prueba aislada del reloj `(249,157)` por un teorema
paramétrico. Para cualquier semilla `N` y cualquier primer cruce de coeficiente
físico de 92 rachas con reloj `(k,d)`, si

\[
3^d(H+1)^{92}<2^kH^{92},\qquad
H=28000000000000000000,
\]

entonces el extremo físico satisface `orbit N k < N`. Se conservan el mismo
original `N`, la historia física, el reloj `k`, el contador impar `d` y el
libro aditivo exacto. La existencia del primer cruce no se deduce de la
desigualdad: permanece como una premisa separada.

## Pieza nueva en Lean

`Terras92EnvelopeClass.firstDescentAtPaidClock` supone:

- `input : TerrasUniform91.Inputs`;
- `2 ≤ N`;
- `FirstContraction N k`;
- `oddRuns N k = 92`;
- `oddCount N k = d`;
- `EnvelopePaid k d`, que es exactamente la desigualdad anterior.

Concluye simultáneamente

\[
C^k(N)<N,
\qquad N\le C^j(N)\ (j<k),
\qquad 2^kC^k(N)=3^dN+A_k.
\]

El caso `N≤H` consume la entrada finita ya registrada en
`TerrasUniform91.Inputs`; para `H<N`, el producto de los 92 comienzos de racha
contradice la envolvente si el extremo no desciende.

Lean también certifica la instancia nueva
`Terras92EnvelopeClass.firstDescentAt251158`: el reloj `(251,158)` paga la
envolvente con margen relativo `0.329143960337`, bajo las premisas físicas
originales.

## Contraste único predeclarado

Se contrastó sólo el siguiente candidato natural por contador impar,
`(251,158)`. Un replay entero lineal, sin muestreo, verifica una fuente exacta:

```text
N = 2917977197351959631651777880825958017777753825312587685792772645426892266491
k = 251
d = 158
rachas impares = 92
extremo = 1957542626443593415469414326745178949409415033903372058978637225340399799475
```

El replay comprueba:

- `2^j ≤ 3^{d_j}` para todo `j<251` y `3^158<2^251` al final;
- exactamente 92 rachas y 158 pasos impares;
- todos los estados anteriores son al menos `N`;
- el extremo es estrictamente menor que `N`;
- la desigualdad gruesa de 92 factores.

Esta realización concreta se clasifica como `DIAGNOSTIC_EXACT_REPLAY`, no como
teorema Lean. Lean sí certifica sin axiomas el contador impar, las 92 rachas y
el extremo exacto del mismo testigo. El cuantificador de primer cruce queda en
el replay para evitar recalcular ingenuamente 251 órbitas dentro del kernel.

## Auditoría

- Lean `4.21.0`, un hilo, advertencias como errores.
- Hoja principal: `PASS`.
- Reimportación separada: `PASS`.
- 267 padres cotejados; ningún padre recompilado.
- Axiomas del teorema final: `propext`, `Classical.choice`, `Quot.sound`.
- SHA-256 de la fuente Lean: `e59fb603a765a09b74474391b56e5e8bc498f7df11cd508b362468156c59bc47`.
- SHA-256 del objeto Lean: `0bf32005b4d4913b459cfcfa1e67b34014c05ca9df452c85584bd3b16715cbf4`.
- SHA-256 del recibo principal: `4f0c44e5ccf923aed018537cac1042c8eb85c6627a6336b832a5cdec02ad9793`.
- SHA-256 de la auditoría fuente: `1ff833e9ef26419aaa00c463c52620fe339fd76753c0815a005ad079233f885d`.
- SHA-256 de la auditoría objeto: `de024d88d2cf2189dca253202028429238765b17cf2bc8508f518dac094a74fd`.
- SHA-256 del recibo de auditoría: `2eeb611996bede2801adc01a033a37a6ff37380b63a6ef3c11104dc1774f2bde`.
- SHA-256 del replay: `25dc636625de6cf05efa64c7278bf6fcd311b2cb48d5cf38169315b972f8a686`.

## Lectura De Bono

- Blanco: se separaron pago aritmético, admisión física y existencia del
  primer cruce; sólo el primero basta para el lema paramétrico una vez dada la
  segunda.
- Rojo: el margen grande del reloj siguiente sugería que Weaver era
  innecesario en la parte gruesa; el contraste lo confirma.
- Negro: la desigualdad no demuestra que todos los primeros cruces de 92
  rachas la paguen. Confundir esa condición con cobertura cerraría falsamente
  la frontera.
- Amarillo: queda un lema reutilizable para todos los pares futuros, sin
  repetir la prueba de producto ni tocar el libro aditivo.
- Verde: (1) un tamiz físico de 92 rachas debe dividir los relojes entre la
  clase pagada y excepciones; (2) las ventanas Weaver deben reservarse sólo
  para esas excepciones.
- Azul: integrar la clase pagada y no abrir nuevas ventanas hasta disponer de
  un productor o tamiz sonoro para la parte residual.

## Primer bloqueo y próxima obligación

Falta un teorema de admisión/corte para 92 rachas que, desde el mismo primer
cruce físico, demuestre la disyunción

\[
\operatorname{EnvelopePaid}(k,d)
\quad\text{o bien}\quad
(k,d)\in E,
\]

con `E` una familia residual controlada y explícita. Sólo entonces tiene
sentido aplicar Weaver a `E`. Sin ese puente, el resultado es una clase
no vacía y reutilizable, no cobertura uniforme de la frontera 92.

Se preservan:
`NO_DENSITY_THEOREM`, `NO_RHO_CERTIFICATE`, `NO_ALMOST_ALL` y
`NO_GLOBAL_COLLATZ_CLAIM`.
