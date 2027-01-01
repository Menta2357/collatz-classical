# Base0 · Dominio exacto de las exclusiones

El teorema `Base0Domain620.single_residue` comprueba en Lean que, para todo índice u, la unión de las exclusiones de Base0 de `CollatzResidualBase0Historical620` es exactamente u ≡ 45774844 (mod 75497472). Esto incluye las guardas anteriores sin contarlas dos veces.

En el soporte w(t) = 63484 + 73728t, todos los índices son admisibles y tienen rango 1. Por tanto, en ese soporte, el caso cubierto es exactamente t ≡ 620 (mod 1024), o equivalentemente 1024 divide a B(t)+1 = 1884 + 2187t. El inverso de 2187 módulo 1024 es 803. La primera posibilidad de falsación era una guarda anterior fuera de esta clase. Se descartó desplegando la unión completa y comprobando cada inclusión en `early` y `covered_iff_added`.

El teorema `split_remaining` separa las obligaciones sobre los índices exteriores (`Outside`) de las del soporte con orden 2-ádico entre 0 y 9 (`LowOrders`). La conclusión buscada en cada índice es la transferencia de la llegada a 1 desde X al Y del mismo índice. La hipótesis de transferencias para todos los menores usada por algunas coberturas regionales no se desprende de una mera comparación de tamaños.

La equivalencia `convergence_iff_split` preserva literalmente `CollatzResidualP2H0.Remaining65`. Esta clasificación no añade una exclusión nueva. No cambia ninguna órbita, reloj ni coste y no demuestra Collatz. El próximo contraste en el soporte es el orden 9 exacto, t ≡ 108 (mod 1024). Para retirarlo se requiere la transferencia en toda esa progresión usando sólo las premisas disponibles, con las historias físicas del mismo origen.

## Evidencia

El módulo `Base0Domain620.lean` importa `CollatzResidualBase0Historical620`. Se utilizó Lean 4.21.0 con dependencias ya compiladas. Véanse `AuditDomain620.lean` y `RECIBO.txt` para la reimportación y los axiomas de las siete declaraciones públicas.
