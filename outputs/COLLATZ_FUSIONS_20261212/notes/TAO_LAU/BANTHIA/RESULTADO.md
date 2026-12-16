# Banthia, conteo de originales y catálogo F5

## Alcance certificado

Lean 4.21 verificó [LocalFifths.count_bound](../../../lean/LocalFifths.lean) y una
importación independiente. El lema toma una propiedad fija
`G n` del entero original y un denominador entero positivo `D`. Su hipótesis
es una cota local para cada entero `M`.

\[
\#\{n<M:M<5n,\ G(n)\}\ge\lfloor M/D\rfloor.
\]

Si \(C(N)=\#\{n<N:G(n)\}\), para todo \(N<5^k\) se tiene

\[
5N\le4D(C(N)+k).
\]

La ventana exterior es disjunta de los originales menores que
\(\lfloor N/5\rfloor\). Las posibles pérdidas de redondeo en un nivel
suman como máximo \((N\bmod 5)+4(N\bmod D)\le 4D\) en esta escala.
La inducción admite originales que llegan al mismo destino y cuenta
cada original una sola vez.

## Sustitución matemática con fuente externa

El [enunciado en Solution.lean de Rahil Banthia](https://github.com/anotb/collatz-density-local/blob/0f1a66dc3d2ceb5f80d608447a8b6fc637759502/Solution.lean)
proporciona la hipótesis para \(D=2^{2^{2560}}\) y \(G(n)\) igual a ser
impar y llegar a 1 en ambos presupuestos del autor, ordinario
\(\lfloor10.42818\log n\rfloor\) y Syracuse \(\lfloor3.47606\log n\rfloor\).
Se ha cotejado la firma y su uso de `Route.additive_density`. El objeto
externo no está compilado ni importado en esta hoja. La conversión de
la parte entera racional a división natural y la sustitución son en papel.

Al tomar \(k=\lfloor\log_5 N\rfloor+1\) para \(N\ge1\), resulta
\(C(N)\ge 5N/(4D)-O(\log N)\). Por sumación de Abel en los anillos
\((U,V]\) de [la vía Tao–Lau y F5](../RELEVO_COLLATZ.md),

\[
\sum_{U<n\le V,\ G(n)}1/n \ge \frac5{4D}\log(V/U)-O(1).
\]

En efecto, la integral del error es acotada por una constante por
\(\int_U^V (1+\log t)t^{-2}\,dt\) y el término inferior de borde
tiene módulo a lo sumo 1. El peso total impar es
\(\tfrac12\log(V/U)+O(1/U)\). Al aplicar el control de prefijo y sufijo
de F5, válido para el presupuesto ordinario anterior más amplio de
\(10.46\log n\), se obtiene en papel
\(\kappa_x\le1-5/(2D)+O(1/\log x)\) bajo las hipótesis de ese informe.
Se sustituye la garantía anterior para los mismos originales. Sumarlas
duplicaría posibles contribuciones.

La mejora afecta a una constante positiva. Queda abierta la desaparición
del defecto, incluido el [término de encuentros tardíos](../FRANJA_SEIS/COALESCENCIA/RELEVO_COLLATZ.md).
La cota de Banthia está formulada para el destino 1. Aplicarla a la cuenca
de otro destino exigiría una prueba adicional.
