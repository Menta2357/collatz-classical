# Weaver × Terras 91: primer reloj de la frontera de 92 rachas

## Veredicto

`PASS_SCOPED`. Queda retirado el reloj físico exacto

\[
(k,d)=(249,157)
\]

para un primer cruce de coeficiente con exactamente 92 rachas. No queda demostrada la cobertura de todas las trayectorias con 92 rachas.

## Enunciado certificado

`Terras92Clock249157.firstDescentAtBoundaryClock` supone:

- `input : TerrasUniform91.Inputs`;
- `2 ≤ N`;
- `FirstContraction N k`;
- `oddRuns N k = 92`;
- `(k, oddCount N k) = (249,157)`.

Concluye simultáneamente

\[
C^k(N)<N,
\qquad
N\le C^j(N)\quad(j<k),
\qquad
2^kC^k(N)=3^{d}N+A_k.
\]

La existencia del primer cruce sigue siendo una hipótesis; no se ha convertido una comprobación finita en un productor global.

## Contraste predeclarado y prueba

Se usó una sola envolvente, deliberadamente gruesa. Para

\[
H=28000000000000000000
\]

Lean verifica por aritmética entera exacta

\[
3^{157}(H+1)^{92}<2^{249}H^{92}.
\]

El margen relativo es aproximadamente `0.105525280448`. Si `H<N` y el extremo no descendiese, el producto físico de los 92 comienzos de racha daría la desigualdad contraria. Esto excluye a la vez la igualdad `C^k(N)=N` y el desplazamiento positivo. Para `N≤H` se consume exactamente la premisa finita ya registrada en `TerrasUniform91.Inputs`.

## Lectura De Bono

- Blanco: reloj, 92 rachas, historia física, primer cruce y libro aditivo son los del mismo `N,k`.
- Rojo: el gran margen sugería que las ventanas Weaver serían innecesarias en este reloj; la prueba lo confirma.
- Negro: no existe aquí un productor que reduzca todo primer cruce de 92 rachas a este reloj ni a una lista finita certificada.
- Amarillo: la envolvente sin descuento excluye también ciclos de igualdad; evita pedir una extensión `Hercher92` para este caso.
- Verde: (1) clasificar el siguiente reloj de 92 rachas por el mismo margen grueso; (2) reservar ventanas Weaver sólo para los relojes cuyo margen grueso falle.
- Azul: cerrar este reloj como `LISTO` y no extrapolarlo a cobertura 92.

## Verificación

- Lean `4.21.0`, un hilo, advertencias como errores.
- Hoja principal y auditoría por importación separada: `PASS`.
- 267 padres cotejados; ningún padre recompilado.
- Axiomas del teorema final: `propext`, `Classical.choice`, `Quot.sound`.
- SHA-256 fuente: `dba046afac24e2d894c2875c6c18837ef4d0213f401893b87221a95a03e19e14`.
- SHA-256 objeto: `7d7eaa1bfc5482295d6cc5a4a18786dfb0d5c05336021a793c46da29eca4418e`.
- SHA-256 recibo principal: `8429b344a003539a1ef0a9830845007ae62f7fbe431a86a11c383a2bdfc14ef9`.

## Límite de la conclusión

No se afirma densidad, casi-todos, certificado rho, cobertura uniforme de 92 rachas ni Collatz global. El siguiente paso exacto es obtener del productor físico o del tamiz el siguiente reloj de 92 rachas y aplicar una sola desigualdad de envolvente antes de abrir nuevas ventanas.
