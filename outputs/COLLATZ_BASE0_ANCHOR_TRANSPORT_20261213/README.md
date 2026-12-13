# Dos familias del cilindro 45 por cambio de ancla

Para un índice natural `a`, sea `C(n)` la llegada a 1 y sea

$$
P(a) := C(3a+2)\Rightarrow C\bigl(3^2(3a+2)+2\bigr).
$$

En las dos familias de abajo el índice original es `a(t)=45+196608t`.
Con la [hipótesis inductiva original](../COLLATZ_BASE0_CYLINDER45_20261213/lean/Base0Return45.lean#L11),
cada familia satisface `P(a(t))` para todo natural `j`. La hipótesis exige
`P(i)` para índices impares estrictamente menores que `a(t)` con
`Eligible0 i`, distintos de 15 módulo 32 y fuera de Direct27.

Los números negativos en los nombres indican residuos. Todas las órbitas
de estas pruebas son de naturales positivos. El mapa abreviado divide
los pares por 2 y sustituye los impares por `(3n+1)/2`. Cada camino de
`k` pasos con `o` pasos impares y aditivo `B` satisface
`2^k F^k(x) = 3^o x + B`. Los [ocho caminos](data/anchors.json)
conservan también el orden físico de las paridades.

## Primera familia

En [Base0AnchorM2](lean/Base0AnchorM2.lean), se toman

$$
t=2^{40}(j+1)-2,\qquad u=3^{19}2^{19}(j+1)-1107.
$$

Escribimos `L(t)=377+3^13 t`, `S(t)=5+3^9 t`, `X(u)=3u+2` e
`Y(u)=27u+20`. Las órbitas de L y X se encuentran tras 40 y 19 pasos.
Las de S e Y se encuentran tras 38 y 17 pasos. Así, de `C(L(t))` se
deduce `C(X(u))`. La transferencia `P(u)` está justificada por Direct27
o por la inducción, pues el auxiliar cumple las guardas y

$$
a(t)-u=215563422373381248+215563422373773312j>0.
$$

Se obtiene `C(Y(u))` y de ahí `C(S(t))`. Esto prueba `I(t)`,
la implicación desde L hasta S.

## Segunda familia

En [Base0Cross163](lean/Base0Cross163.lean), la nueva entrada T y el destino v cumplen

$$
T=2^{71}(j+1)-163,\qquad v=3\cdot 2^{63}(j+1)-2,
\qquad v+2=\frac{3}{256}(T+163).
$$

El destino está en la primera familia con parámetro `3·2^23(j+1)−1`.
Como `T−v=253·2^63(j+1)−161>0`, la hipótesis original para `a(T)`
también sirve en `a(v)`. Las órbitas de L se encuentran tras 64 y 56
pasos. Las de S se encuentran tras 71 y 63 pasos. La prueba usa
`C(L(T)) → C(L(v)) → C(S(v)) → C(S(T))`.

En ambos casos se vuelve al índice de partida mediante
[finishFromI](../COLLATZ_BASE0_CUTS34_20261213/lean/Base0Cuts34.lean#L35).
Este paso conserva los caminos originales y deduce la transferencia de
`25+110592t` de la misma hipótesis. Las dos progresiones quedan excluidas
como primer fallo de esta inducción. El complemento de rango cero sigue
abierto. El certificado sólo usa la razón de pendientes indicada en esta
instancia.

## Comprobación

Desde la raíz del repositorio con Python 3.10 o posterior, ejecute

```sh
python3 -IB outputs/COLLATZ_BASE0_ANCHOR_TRANSPORT_20261213/verify.py
```

El verificador comprueba las [huellas](SHA256SUMS), las
[dependencias](dependencies.json), los [recibos de las dos auditorías](receipts.json),
los coeficientes afines, las paridades y los márgenes. Con `--lean` reconstruye
las fuentes fijadas con Lean 4.21.0 y repite las dos auditorías separadas.
