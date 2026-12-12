# Collatz · Balance para decidir la siguiente ronda

12 de diciembre de 2026, Madrid · Codex y Nexo

**La equivalencia de Base0 y Base65 es el resultado de mayor alcance lógico del proyecto.** Los cinco responsables han entregado sus resultados. Tras las hojas Lean de K2 y Terras, Nexo ha integrado una familia de reserva 15 que reduce Base0. Siguen abiertas las dos obligaciones universales.

## Acuerdo con Nexo tras las cinco entregas

Nexo confirmó las dos reimportaciones de reserva 15. Codex cotejó las huellas de ambos recibos y reprodujo las 422 aristas de los ocho recorridos. La [comprobación de alcance](RESERVA15_ALCANCE.md) explica por qué la progresión estaba fuera de la cobertura anterior. El siguiente objetivo compartido es cubrir salidas vecinas con una regla que requiera menos de 162 bits de $r$ y conserve los índices admisibles.

Nexo confirmó la recepción del recibo de K2. En K2, reserva 25, el responsable de Base65 debe evitar los relojes descartados de 2/0 a 46/44 para $s=8+2^{23}z$. La siguiente prueba útil es obtener $C(A)\Rightarrow C(X(e))$ mediante otra fuente admisible o un enlace diferente. Se conserva el mismo $Y(a)$.

## Qué está demostrado

Sea $F(x)=x/2$ en los pares y $F(x)=(3x+1)/2$ en los impares. Escribimos $C(x)$ cuando la órbita llega a 1. Para cada índice $i$, la transferencia que se quiere probar es

$$
P(i)\quad=\quad[C(3i+2)\Longrightarrow C(27i+20)].
$$

El [teorema vigente](../lean/CollatzResidualBase0Reserve15Witness.lean#L35) establece

$$
(\forall n>0,\ C(n))\quad\Longleftrightarrow\quad
\text{Remaining0}\ \land\ \text{Remaining65}.
$$

Cada condición pide $P(i)$ en una población de índices que sobrevive a las exclusiones certificadas. El rango $J=\nu_2(i+2)$ debe ser menor que 14 en ambas. Base65 exige además $i\equiv65\pmod{81}$. Base0 tiene sus propias [condiciones de admisión](../lean/VecinosResiduals.lean#L9). Base0 incluye índices de distintas clases de congruencia. Acotar $J$ deja infinitos índices posibles.

**Qué cambió en la demostración.** En Vecinos, un rango alto $J\ge14$ se reduce a dos auxiliares de rangos $2$ y $J-11$. En [WholeQ](INTEGRACION_BASE0_Q_COMPLETA/RESULTADO.md), primero se justifican transferencias fuera de la clase histórica mediante una inducción por rango. Luego se recupera la inducción local. Así puede usarse incluso un auxiliar de índice mayor si la prueba de su admisión es independiente. El punto crítico es impedir la dependencia circular.

WholeQ retiró la familia completa $j=2+2^{24}s$, incluidas **458.657 clases adicionales de $s$ módulo 524.288**. La cuenta anterior era de 65.631 clases. Son clases del parámetro de esa familia. La ampliación sin reserva cubre el productor histórico $t\equiv620\pmod{1024}$, órdenes 10 a 12, cuando $8192\nmid v+1$. La [integración de reserva 15](../receipts/RECIBO_INTEGRACION.txt) añade $t=1178193516+2^{190}j$ y mantiene literalmente el [residual de Base65](../lean/CollatzResidualP2H0.lean#L104).

### Ejemplo comprobable

La [hoja de rango uno](../lean/RankOne65Descent.lean) prueba para todo $s\ge0$ que $Y=17084+559872s$ cumple $F^8(Y)=16220+531441s$. Ambos dejan resto 20 al dividir por 27. La diferencia es $864+28431s>0$. Para $s=0$,

$$
17084\to8542\to4271\to6407\to9611\to14417\to21626\to10813\to16220.
$$

El recorrido sube por encima del inicio antes de bajar. Hay cinco pasos impares y $2^8 F^8(Y)=3^5Y+908$. El descenso físico es incondicional en esa familia. Para deducir convergencia, esta hoja usa la convergencia de las etiquetas positivas menores. Una transferencia restringida de Base0 no concede automáticamente esa premisa.

## Frentes y primera obligación pendiente

| Frente | Resultado con su alcance | Qué queda abierto |
|---|---|---|
| Base0 y Vecinos | [Reserva 13 completa](../lean/CollatzResidualBase0Reserve13.lean) en el productor histórico, [partes de reserva 14](../lean/CollatzResidualBase0Gap7.lean) y [una clase de reserva 15](RESERVA15_ALCANCE.md) con cuatro auxiliares. | En orden 10 y fase 3, el [ensayo con dos auxiliares](BASE0_VECINOS_RANK/RELEVO_BANTHIA_R4.md) fallaba en el enlace central. Queda extender el nuevo enlace de $r=4+2^{162}j$ al resto de $r$. |
| Base65, K2, Cogentic y Principia | [K2 de reserva 5 y Shadow32](INTEGRACION_R5_SHADOW32/RESULTADO.md), D12, Monks89, R26 y P2-H0 se conservan según sus dominios. La progresión de Principia usa etiquetas menores. | [Reserva 25 en Lean](K2_COGENTIC/R25/CORTE_36_34/RESULTADO.md). En $s=8+2^{23}z$ los prefijos 22/20 tienen 11/9 impares. Quedan excluidos los 45 pares con diferencia dos hasta 46/44, incluido 36/34. La vuelta al mismo $Y(a)$ requiere `LowResidual0` y $C(A)\Rightarrow C(X(e))$. Falta esta implicación. |
| Cobertura D2 | [Tabla Lean](../lean/CoberturaD2RestOneTable.lean#L408) de 3.456 clases normalizadas módulo 20.736. El puente desde $2n+1$ ya está en la prueba. | Siguen `restOne` y `smaller`. [D2-615, nuevo corte](D2_COBERTURA/ROW615_DOS_BRAZOS_W4/RESULTADO.md). En papel, $F^4(W)=Y(i)$ para un índice menor elegible, pero falta deducir $C(X(i))$ desde alguno de los 467 índices disponibles. |
| 701 y 937 | Lean para los encuentros 35/35 y 39/39 de 701 y el productor de reserva 5 de 937 con sus guardas. En otra rama de 937 Nexo cotejó en papel una etiqueta $20\bmod81$ menor que $0{,}41Y$, para $66\le r\le74$ y las condiciones heredadas, incluido $N\equiv9013\bmod65536$. | A7–S1 necesita precio y etiqueta simultáneos. Distinguir $Y=F^{11}(N)$ del origen $N$. Los conteos de 937 para productores y refinamientos distintos no se suman. |
| Front4b, A2, B8, Q67/Q68 y Q81 | [Cuatro capturas integradas](Q81/INTEGRACION_PAREJA_DEFICIENTE/RESULTADO.md) en la partición Q81 de $r=5$. [Descenso etiquetado en 170 pasos](../lean/Q81R5Label170.lean#L65) dentro de la doble racha. | Seguir cada salida débil hasta descenso, fuente admisible o reentrada que pueda repetirse con rango menor. La cuarta fuente es $79\bmod81$, por lo que su uso directo en D2 falla. Contraste de diez cortes. |
| Escape B-R18, P5–R, A/M y NR65/66 | Escape aporta en papel una captura tras una expansión cuando hay suficientes doses posteriores. A2, P5–R y NR65 tienen reglas locales. | Acreditar la continuación física y el presupuesto ante cambios aperiódicos. Una salida de banda o la simple reducción de un cofactor no garantizan la siguiente admisión. |
| Terras y Weaver | [Lean hasta 91](../lean/TerrasUniform91.lean#L41) bajo primer cruce y premisas externas. [Regla de 92](Terras/RESULTADO_TERRAS92_ENVELOPE_CLASS.md) verificada para los relojes que pagan la desigualdad, incluido 251/158. | Caracterizar los relojes admisibles que no satisfacen la desigualdad y justificar su descenso. Se requiere el primer cruce físico. |
| F3, R21, Mazur, Tao, Lau y Banthia | [Reducción en papel](TAO_LAU/BANTHIA/COALESCENCIA_TARDIA/HISTORIA_ALTA/RELEVO_COLLATZ.md) para pares tardíos con al menos una historia que permanece por encima de $K$. | Acotar $P_{p,K}$ cuando ambas historias ya visitaron $[1,K]$, conservando pesos por original y los dos plazos. |
| Otras líneas del inventario histórico | UV93/121, R27, LOWER-SIX, NR146, AB9, Q94, Q4841883, M21 y PPC dan criterios locales. KL2003 y F3 aportan conteos. F1/F2, Baker, AP-(R), autómatas y RD9 sirven de antecedentes y controles. | Faltan activación, control de recargas o cotas uniformes según la vía. El antiguo criterio RD9 de seis pasos quedó refutado. Evitar extrapolar de un catálogo finito o de un problema auxiliar. |

## Contraste acordado con Nexo

En $t=1178193516$, de orden 10, fase 3 y reserva 15, $v+1=2^{15}\cdot125957945$ y $U=133878432497490$. Reproduje las dos trayectorias abreviadas hasta su primera llegada a 1. Desde $U-19$ son 204 pasos, 99 impares. Desde $U-5$ son 277 pasos, 145 impares. Con 73 pasos de diferencia, al llegar la segunda a 1 la primera está en 2. Después alternan en fases opuestas. Un encuentro anterior al mismo tiempo habría forzado idéntica primera llegada a 1. Este testigo descarta un encuentro síncrono con esas fuentes. La [nueva transferencia](../receipts/RECIBO_WITNESS.txt) usa otros extremos y un encuentro en 147 y 178 pasos.

Nexo comunica en papel una subfamilia infinita con encuentro por cada reserva $\alpha\ge15$. El salto que se busca es pasar de «para toda reserva existe una subfamilia» a «para toda semilla de una rama fijada existe una salida admisible». El primer objetivo completo es la fase $h=10,\ \sigma=3,\ \alpha=15$.

## Qué se puede combinar

1. **Base0 × Vecinos × bloques inversos.** Conservar la separación de inducciones de WholeQ. Ensayar otras traslaciones con igual pendiente, idea sugerida por el [trabajo de Banthia](https://github.com/anotb/collatz-density-local). Exigir paridades, los dos extremos físicos y admisión independiente de cada transferencia. El resultado de densidad no provee estos datos.
2. **K2 × Monks × D2.** Usar las condiciones sobre ambos brazos como filtro previo. La [suficiencia de progresiones de Monks](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf) motiva trabajar con etiquetas. La reducción a transferencias restringidas requiere además recuperar el antecedente y el consecuente en el mismo origen.
3. **Q81 × 701/937.** Para la inversa $w=(2^aU-1)/3$, filtrar primero $2^aU<3N+1$ y $2^aU\equiv61\pmod{81}$ para $w\equiv20\pmod{27}$. Comprobar la otra órbita y la inducción aplicable. La [referencia de Weaver](https://rstation.ai/problems/collatz/papers/143/v1) trata hasta 86 rachas si existe el primer cruce. Las condiciones del caso 92 no se cumplen en el prefijo Q81 revisado.
4. **R21 × Tao × Lau.** [Tao](https://arxiv.org/abs/1909.03562) controla mínimos en densidad logarítmica. El [teorema 1.3 de Lau](https://hexagonmath.org/pdf/2610.00249v2) da masa positiva de predecesores para un destino fijo coprimo con 3. De ahí el interés de demostrar que el peso logarítmico de originales sin certificado de llegada a 1 tiende a cero en escalas no acotadas. La cuenta de llegadas rápidas de Banthia no alcanza las dos ramas tardías de la estimación actual.

## Límites que conviene conservar

En la vía de mínima etiqueta no convergente, Nexo comunicó en papel la cota ternaria $a\le9$, con $a=\nu_3(36u+27)$. En el nivel 9, su balance deja 701 y 937 entre 162 clases de cofactor módulo 972. Esta revisión no volvió a comprobar las 160 exclusiones ni las emplea como premisas de la equivalencia Lean. El recuento se refiere al nivel 9 de esta vía y no a todas las semillas.

- Cobertura comunica un enlace de profundidad variable para toda la cola $b=\nu_3(g)\ge38$ de su familia de reparación. Pendiente el tramo $2\le b\le37$. Cogentic limita la altura y el reloj con un exceso de divisiones acotado. Ambos resultados son de papel. Su aplicación a los dos brazos de K2 aún requiere demostrar la compatibilidad de las hipótesis.
- Descenso informa de una nueva salida etiquetada en el paso 141 en la rama de 937 con $r=20$ y $q=228+512z$. Se mantiene separada de la familia de precio inferior al 41 % de su origen.
- En la [comparación de Monks y Angeltveit](MONKS_ANSARI/CONTRASTE_P17/INVARIANTE_PROFUNDIDAD/RELEVO.md), cambiar la profundidad sí altera el desfase. El brazo pendiente sigue sin encajar en el contraste descrito. El obstáculo es específico de esos recorridos.
- En Tao–Lau el destino al que aplica la cota de predecesores debe mantenerse fijo. El presupuesto incluye los originales sin certificado dentro del plazo. Para los ensayos de otras disciplinas, los radares aportan ideas pendientes de una correspondencia matemática verificable.
