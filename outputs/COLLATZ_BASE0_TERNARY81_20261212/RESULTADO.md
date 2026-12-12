# Base0 · Dos transferencias para la primera salida ternaria

Escribimos X(x)=3x+2, Y(x)=27x+20 y P(x) para la implicación entre la llegada a 1 de X(x) y la de Y(x), en ese orden. El mapa abreviado divide por dos los pares y lleva un impar n a (3n+1)/2. El índice original es u(t)=508+768t.

## Alcance

Se toma t=2+81q, para q natural. Siempre falla la admisión directa del índice c(t)=2778402+4194304t de W768, porque 3 divide a c(t)+1. El nuevo teorema `indirect` demuestra P(c(t)) cuando q ≢ 2 (mod 3), bajo la hipótesis del residual reducido. El teorema `transfer` completa P(u(t)) cuando además t ≢ 741 (mod 1024). En particular, `first_transfer` da P(2044) con esa hipótesis.

## Tres recorridos nuevos

La reducción ternaria sugiere cambiar una transferencia no admisible por dos transferencias exteriores. Se eligen b=2791752+84934656q y v=70586536+2147483648q. La tabla da los libros de las tres rutas, con la identidad 2^n y=3^o x+B desde el inicio x hasta el destino y.

| Inicio | Destino | Palabra | Pasos | Impares | Aditivo |
|---|---|---|---:|---:|---:|
| X(c) | X(b) | EE | 2 | 0 | 0 |
| X(v) | Y(b) | EOEEOOOOOEE | 11 | 6 | 3862 |
| Y(v) | Y(c) | EEOOEEOEO | 9 | 4 | 628 |

La llegada de X(c) a 1 implica la de X(b). Usamos P(b) para obtener la de Y(b), y por el segundo recorrido también la de X(v). P(v) y el tercero justifican la de Y(c). Los libros originales de W768 se consumen por importación. En particular, el final de 14 pasos desde Y(c) conserva el mismo Y(u(t)). Las transferencias lógicas no añaden pasos orbitales.

Ambos auxiliares son múltiplos de 8, admisibles de rango 1 bajo la guarda y mayores que el original. Todo el dominio retirado tiene resto 4 módulo 8. El uso del residual ampliado es independiente de las familias retiradas. Una hipótesis que cubriera sólo índices menores no bastaría.

## Contabilidad y límites

Las nuevas clases t ≡ 2,83 (mod 243) son disjuntas de la retirada previa, como certifica `disjoint`. Con la misma excepción diádica, en el período común 243·1024=248832 de t añaden 2·1023=2046 clases a las 162·1023=165726 anteriores. El total local es 167772. Estas cuentas son aritmética de parámetros y no afirman densidad orbital.

El primer fallo del nuevo auxiliar ocurre en q=2, t=164, donde 3 divide a v+1. El teorema `obstruction` prueba la condición exacta. Además, siguen fuera de esta ampliación otros valores t ≡ 2 (mod 3) y la excepción diádica. El siguiente contraste propuesto es t=5, que exige otro enlace o una justificación distinta de P(c). Siguen abiertos el nuevo Remaining0 y el mismo CollatzResidualP2H0.Remaining65.
