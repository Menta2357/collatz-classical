# Q81 r=5 · consumidor del complemento (5 diciembre 2026)

**Veredicto:** `PASS_CONDITIONAL_KERNEL`. Se certifican los consumidores del complemento indicados, no la activación universal de sus palabras. No se modifica la hoja histórica ni se publica este artefacto.

## Dominio y libro fijo

Se conserva una sola semilla original `N`, con `N≥2048`, `8N≤Q`, `25N<Y`, `4Y<101N`, `Y%27=20` y una historia física `Segment N Y j S B`. Cuando la primera arista física desde `Y` tiene valoración `a` y termina en `A`, su libro desde el mismo `N` es exactamente

\[
\operatorname{Segment}\bigl(N,A,j+1,S+a,3B+2^S\bigr).
\]

La hipótesis histórica de que `Y=T^90(N)` y la activación de la arista concreta pertenecen al productor separado; este módulo no las fabrica a partir de las desigualdades de banda.

## Casos certificados

| Rama física | Guarda exacta derivada | Consumidor probado |
| --- | --- | --- |
| `a=4` | `16A=3Y+1`, `A%3=1`, `16A<81N+25`, `3A+1<2Q` | `Q81GrowingOneDecision.finish_phase_one_bank`, conclusión `Settled N Q` |
| `a≥5` (en particular `a=5,6`) | `A<Q` y `A<3N` | `Front4bB8Weak.consumeUnderThree`, conclusión `Outcome N Q` |
| `a≥7` | `128A≤3Y+1<128N`, luego `A<N` | descenso físico directo, incluido en `Outcome N Q` |
| segmento físico de seis dosis | `Segment Y U 6 12 3367`, `4096U=729Y+3367`, `U%3=1`, `16U<81N+25`, `3U+1<2Q` | `finish_phase_one_bank`, conclusión `Settled N Q` |

Para las seis dosis, el módulo **consume** el segmento físico con libro `(6,12,3367)`. La hoja histórica `Q81R5Historical.six_twos` construye ese mismo tipo de segmento desde la palabra `[2,2,2,2,2,2]` en su subclase; no se ha importado ni re-compilado esa hoja para este recibo. La positividad e imparidad de `U` proceden del extremo físico del segmento, no de la ecuación afín por sí sola.

`Outcome N Q` puede contener `FrontierBelow N Q`. No se identifica con `Settled N Q` ni se afirma cobertura total. Las valoraciones iniciales `a≤3` siguen abiertas como generalidad.

## Revisión de método y límites

La revisión en papel independiente no halló defecto en las guardas. Se preseleccionaron los umbrales `a=4` (entrada de banco) y `a=7` (descenso directo) como contrastes simbólicos; no se hizo barrido de órbitas. La primera representación del caso de seis dosis exigía un predicado `Twos` adicional y agotó el presupuesto de elaboración del módulo en dos intentos, sin producir recibo PASS. Se sustituyó por el segmento físico que entrega el productor histórico, conservando el mismo libro y sin elevar heartbeats ni recompilar padres. Esta sustitución cambia la interfaz, no promueve el libro afín a evidencia física: `Segment` incluye explícitamente la historia física.

**Bloqueo único:** falta activar/cubrir las palabras físicas necesarias en las ramas restantes, en particular `a≤3`; este consumidor condicional no es una inducción universal sobre todas las semillas.

## Custodia formal

- Lean `4.21.0`, compilación secuencial `-j1` del módulo nuevo y auditoría de importación separada: `PASS_LEAN_MAIN_AND_SEPARATE_IMPORT` en `83.87 s` para el intento final.
- `572` rutas padre cotejadas antes y después; ninguna recompilada ni modificada. Recibo padre congelado SHA-256 `e2221f3672677d66ffb49da8386f7fb7b3ec18940ba32e06d1e293be30086963`.
- Cinco declaraciones auditadas: solo `propext`, `Classical.choice`, `Quot.sound` (la primera usa `propext`, `Quot.sound`); ninguna depende de `sorryAx`, `Lean.ofReduceBool` ni `trustCompiler`.
- [Fuente Lean](../../../lean/Q81R5Complement.lean): SHA-256 `47b68bf7a7a3fb326e06ff17333aa0842d7f5ff4a863af81fc0e2e7c4a4e4473`.
- Objeto: SHA-256 `9beb6a87ef03bd861028507ffd563338476dcd2f16f14eadb758ab07d4abb5a9`.
- Audit: SHA-256 `e9d1bcbb224c8e30394651874c0ec22513c67b6611c45182fe6c229ca4115fce`.
- Salida de axiomas: SHA-256 `abf0ca4ad70b0dc8dc87038cb2b71c6a5341a3c6d2d709a7dd9f953369a9b009`.
- Recibo: SHA-256 `b2fdfc5bf02b7b5c77929f87ea3a3c31c19cab3208c77a27fe757db8aa57136b`.

`NO_RHO_CERTIFICATE · NO_DENSITY_THEOREM · NO_ALMOST_ALL · NO_GLOBAL_COLLATZ_CLAIM`.
