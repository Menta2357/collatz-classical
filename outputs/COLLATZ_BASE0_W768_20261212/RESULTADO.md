# Base0 · Dominio exacto de las cinco rutas de WholeW

Se escribe X(x)=3x+2, Y(x)=27x+20, C para la llegada a 1 y P(x) para la implicación C(X(x)) ⇒ C(Y(x)). En el mapa abreviado los pares se dividen por dos y los impares pasan a (3x+1)/2. Esta ampliación conserva las cinco palabras de WholeW.

## Familia y alcance

Para t natural, sea u=508+768t. Se retira esta familia de las obligaciones de Base0 con las dos condiciones simultáneas

- t ≢ 2 (mod 3)
- t ≢ 741 (mod 1024).

La familia anterior w(s)=63484+73728s se obtiene con t=82+96s y siempre cumple ambas condiciones. El teorema `historical` prueba la inclusión. El recuento por el teorema chino de los restos da 2·1023=2046 parámetros por cada 3072. La familia anterior representaba 32 de esos parámetros. La diferencia es 2014 clases adicionales por cada período de **este parámetro**. Este recuento aritmético no mide la frecuencia de visitas de ninguna órbita.

## Prueba de suficiencia

Los índices de las transferencias auxiliares y el corte común son

- i=2034+3072t
- j=1287+1944t
- c=2778402+4194304t
- K=39116+59049t.

| Inicio | Destino | Pasos | Impares | Aditivo |
|---|---|---:|---:|---:|
| X(i) | X(u) | 2 | 0 | 0 |
| Y(i) | X(j) | 7 | 2 | 22 |
| Y(j) | K | 3 | 2 | 7 |
| X(c) | K | 22 | 9 | 2496200 |
| Y(c) | Y(u) | 14 | 1 | 2 |

Para cada fila de inicio x y destino y se certifica 2^n y=3^o x+B y la palabra física de paridades. Las cinco rutas valen para todo t, incluso donde falla la admisión. La convergencia de X(u) proporciona la de X(i). P(i) permite llegar lógicamente a la convergencia de X(j). Con P(j) se obtiene C(K), de donde se sigue C(X(c)). Finalmente P(c) da C(Y(c)) y por el último recorrido, C(Y(u)). Las tres implicaciones no añaden pasos al reloj de la órbita original.

Los índices i,c son 2 módulo 8 y j es 3 módulo 4. Los tres están siempre fuera del dominio retirado, que sólo contiene índices divisibles por 4. Sus rangos son respectivamente 2, 2 y 0 en el orden i,c,j. Son mayores que u. La hipótesis es el nuevo residual exterior de Base0. Una inducción que sólo concede los índices menores sería insuficiente.

## Necesidad dentro de estas cinco rutas

`rigid` fuerza la parametrización anterior a partir de cualquier realización con esos recorridos. Al eliminar índices se obtienen 256K=19683u+14732 y 3c=16384u+12134. La combinación entera

    u + 768(12101c + 519618) = 508 + 768·859545K

fuerza u ≡ 508 (mod 768). Las ecuaciones fijan los tres auxiliares. La condición ternaria falla exactamente cuando 3 divide a c+1, para t ≡ 2 (mod 3). La condición diádica falla exactamente cuando 8192 divide a j+1=8(161+243t), para t ≡ 741 (mod 1024). Son dos fallos reales de admisión, ya en t=2 y t=741. El teorema `exact_domain` combina ambas direcciones bajo la admisión directa de estos auxiliares. Otros enlaces o una prueba independiente de la transferencia del índice inadmisible quedan fuera de esta necesidad.

## Evidencia y límite

El módulo `CollatzResidualBase0W768.lean` importa WholeW. Se reutilizaron los padres. El recibo incluye una reimportación independiente con los axiomas de 15 declaraciones. El verificador `python3 -IB check.py` reproduce la aritmética de cada prefijo en ambos sentidos. La equivalencia `convergence_iff_remaining` mantiene intacto CollatzResidualP2H0.Remaining65. Las dos obligaciones universales siguen abiertas. La primera prueba pendiente es sustituir el auxiliar c o su enlace en t ≡ 2 (mod 3), separando inicialmente la excepción diádica.
