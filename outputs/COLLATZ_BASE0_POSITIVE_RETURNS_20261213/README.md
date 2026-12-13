# Dos retornos con descenso del parámetro

Para el mapa abreviado F, sea `C(n)` la llegada a 1. Definimos
`L(t) = 377 + 3^13 t`, `S(t) = 5 + 3^9 t` e
`I(t) = (C(L(t)) → C(S(t)))`.

Para cada natural j, la [prueba en Lean](lean/Base0PositiveReturns.lean)
establece las dos identidades físicas

$$
F^k(L(t))=L(t'),\qquad F^k(S(t))=S(t')
$$

y sus consecuencias

$$
I(t)\iff I(t'),\qquad t'<t.
$$

| k | t | t′ | Pasos impares por brazo | t − t′ |
|---|---|---|---|---|
| 23 | 4 077 317 + 2²³ j | 1 063 + 3⁷ j | 7 | 4 076 254 + 8 386 421 j |
| 24 | 13 147 821 + 2²⁴ j | 15 425 + 3⁹ j | 9 | 13 132 396 + 16 757 533 j |

Los dos brazos llegan a los valores correspondientes de la instancia
menor. La convergencia de cada brazo se conserva al quitar o añadir un
prefijo físico finito. Por eso la implicación se transporta en ambos
sentidos sin suponer la convergencia de S.

Por ejemplo, en la primera fila con j = 0 se pasa de 4 077 317 a 1 063.
El primer brazo llega a 1 694 765 726 y el segundo a 20 923 034.
Estos extremos son exactamente L(1 063) y S(1 063).
Todavía hay que justificar I en el destino para deducir I en el origen.
El descenso probado se refiere al parámetro. La cobertura de destinos y
la equivalencia global de rango cero quedan fuera de esta hoja.

## Auditoría

Los [cuatro libros](data/returns.json) registran en cada brazo la
palabra de paridades, los pasos k, los impares o y el aditivo B de
`2^k F^k(x) = 3^o x + B`. El verificador comprueba ambos coeficientes,
las paridades en cada paso, los enunciados, las [huellas](SHA256SUMS),
las [dependencias](dependencies.json) y el [recibo](receipts.json).
Desde la raíz del repositorio con Python 3.10 o posterior, ejecute

```sh
python3 -IB outputs/COLLATZ_BASE0_POSITIVE_RETURNS_20261213/verify.py
```

Con `--lean` reconstruye las fuentes fijadas y repite la auditoría con
Lean 4.21.0. El módulo importa únicamente Base0Anchor45. La prueba
no usa un catálogo de destinos.
