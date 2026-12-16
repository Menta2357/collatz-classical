# Integración de Base0 con dos fuentes

`CollatzResidualBase0TwoSources.convergence_iff_remaining` certifica la equivalencia entre la convergencia de todos los naturales positivos y la conjunción de `CollatzResidualBase0TwoSources.Remaining0` con `CollatzResidualK2R26.Remaining65`.

La ampliación de Base0 es exactamente la progresión histórica `t=3761656942188+2^100*j`, para todo natural `j`. `TwoSources` contiene los índices originales `Base0Regional574.w(t)`. El nuevo `Covered0` une esa familia con todo el catálogo anterior, incluidos los productores de órdenes 10 a 12, excepciones, reserva 67, primera ruptura y Shadow32.

La prueba recupera `LowResidual0` por inducción fuerte sobre el índice original. El consumidor de Nexo recibe únicamente `LocalIH(t)`, que permite transferencias de índices estrictamente menores, con `LowRank` y `Eligible0`. Sus dos fuentes nuevas tienen rangos 0 y 2, con precio `r<s<v<w(t)`. La transferencia antigua en `a(t)` también se consume con su precio estricto certificado.

En esta progresión, el productor conserva `t≡620 mod1024`, la reserva exacta 10 del checkpoint inicial y el pivote `v+1=8192e`, con `e` impar. Para `H=3^12*e` se certifica `H≡32769 mod65536`. La integración retira únicamente el cilindro histórico elegido. El complemento dentro de esa fase y las demás fases siguen pendientes. Los recorridos y libros se importan de la hoja de Nexo fijada por hash.

La proposición `CollatzResidualK2R26.Remaining65` se conserva literalmente en la conclusión. Las exclusiones anteriores de Base65, incluido R5 uniforme, Monks89 y R26, mantienen sus consumidores ya certificados.

Lean 4.21.0 compiló únicamente la nueva hoja con un solo hilo, en el primer intento. La importación separada comprobó el productor, los precios y la firma de transferencia de Nexo, así como la nueva equivalencia. La auditoría transitiva declara solamente `propext`, `Classical.choice` y `Quot.sound`. Las 840 huellas de padres coincidieron antes y después, incluido el objeto Nexo `0b997a7cacb76e56e413509c0847003e9f5e906371271778df4c29f3c0891ae7`.

Las dos premisas residuales de la equivalencia continúan abiertas. Este certificado integra una familia adicional bajo inducción local y conserva el origen de cada recorrido.

[Hoja Lean](../../lean/CollatzResidualBase0TwoSources.lean) · Auditoría · Recibo
