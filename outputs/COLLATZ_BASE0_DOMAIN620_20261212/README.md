# Base0 · Auditoría de las exclusiones

El [módulo Lean](Base0Domain620.lean) identifica la unión completa de las exclusiones de [Base0Historical620](../COLLATZ_BASE0_HISTORICAL620_20261212) con una única clase residual. La [justificación](RESULTADO.md) delimita qué obligaciones siguen abiertas. La equivalencia resultante preserva la definición previa de Remaining65.

El mapa abreviado divide por dos los pares y lleva un impar n a (3n+1)/2. La transferencia en u significa que la llegada a 1 de 3u+2 implica la de 27u+20. La auditoría clasifica el dominio de estas transferencias. No añade casos de convergencia.

## Reproducción

Conserve los directorios hermanos de [la prueba histórica](../COLLATZ_BASE0_HISTORICAL620_20261212), [las fases anteriores](../COLLATZ_BASE0_PHASE103_20261212) y [las dependencias](../COLLATZ_FUSIONS_20261212). Desde este directorio, con Python 3.10 o posterior, ejecute `python3 -IB verify.py`. Se cotejan los cuatro manifiestos, la aritmética de los módulos del productor, las cinco rutas previas y la resolución de importaciones. Para reconstruir en un directorio temporal y ejecutar la [auditoría por importación](AuditDomain620.lean), use `python3 -IB verify.py --lean` con Lean 4.21.0.

El [recibo](RECIBO.txt) registra los dos procesos originales con dependencias reutilizadas, los axiomas de siete resultados y las huellas de las fuentes y objetos originales. Se distribuyen las fuentes. La comprobación de integridad por sí sola no ejecuta el núcleo de Lean.
