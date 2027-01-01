# Integración de Shadow32 en Remaining0

## Alcance exacto

Se retira de `Remaining0` únicamente el cilindro

`i = w(t(j))`, con `t(j) = 23475224034621993373292 + 2^76 j` y `j : Nat`.

`Shadow32 i` expresa esa igualdad existencial. La condición de fase
`(3^12 * e(j)) % 2^32 = 1` está certificada por el productor externo; por sí
sola no amplía el cilindro a todos los índices con esa congruencia.

## Prueba integrada

La hoja [CollatzResidualShadow32.lean](../../lean/CollatzResidualShadow32.lean) importa
`CollatzResidualFirstRupture` y `Base0Shadow32`. En la rama nueva, `restore`
aplica `Base0Shadow32.transfer j` a la hipótesis de inducción fuerte para
índices estrictamente menores que el mismo `i = w(t(j))`. Conserva así
`LocalIH (t(j))` y el precio original. La prueba externa aporta dos libros
físicos de 64 pasos desde las etiquetas `X(v(j))` y `Y(v(j))` hasta el mismo
`terminal(j)`; el enlace desde el origen permanece en `transfer`, sin
reinterpretar esos libros como trayectorias directas desde `w(t(j))`.

La equivalencia certificada es

`(∀ n : Nat, 0 < n → Converges n) ↔
  (CollatzResidualShadow32.Remaining0 ∧ CollatzResidualEleven.Remaining65)`.

Las once exclusiones de Base65 quedan en el mismo segundo miembro. Esta
equivalencia no demuestra todavía la convergencia universal: requiere cerrar
los dos residuales expresados en su lado derecho.

## Activación y auditoría

La hoja separada
[Shadow32Membership.lean](../../lean/Shadow32Membership.lean)
prueba para cada `j` que `w(t(j))` satisface `LowRank` y `Eligible0`. En
particular, el cilindro retirado pertenece al dominio del residual. Su
prueba usa rango 1 y excluye las ramas de `NeighborGuard` mediante las fases
exactas de `w(t(j))`; no añade premisas favorables.

El objeto externo `Base0Shadow32.olean` tiene SHA-256
`e449552320c85a7c327dcf52ee6a35aa7c201299e40724d84183e4b73014de24`.
La hoja principal compiló con Lean 4.21, `-j1` y padres fijados, y pasó una
reimportación independiente con sólo `propext`, `Classical.choice` y
`Quot.sound` como axiomas. Véanse PADRES.sha256,
AUDIT.log y RECIBO.json. La hoja de pertenencia
tiene su propio manifiesto y auditoría en
AUDITORIA_PERTENENCIA.

Los tres archivos de integración principal (`.lean`, `.olean` y
`PADRES.sha256`) quedaron congelados y coinciden por SHA-256 con los usados
por la hoja conjunta R5–Shadow32. No se recompiló ningún padre.
