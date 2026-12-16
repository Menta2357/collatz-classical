# Base0 · Retorno exterior uniforme para h ≥ 13

**Alcance.** Prueba en papel de una confluencia con índice admisible, verificada con coeficientes enteros. Queda por demostrar la implicación de entrada. Sin Lean nuevo ni cambio de los residuales.

La referencia es CollatzResidualBase0OrdersComplete.historical_complement. Sea t = 6764 + 8192z con z natural, q = 602 + 729z y w = 63484 + 73728t. Entonces 1884 + 2187t = 3·8192q y h = 13 + ν₂(q). Para X(i) = 3i + 2, Y(i) = 27i + 20 y C la llegada a 1, se busca C(X(w)) ⇒ C(Y(w)).

## Cambio de fuente

En el corte 13 se obtiene Y(a) con a + 1 = 8192q. Los cuatro retornos OEO siguientes no dan un índice admisible en la propia trayectoria. Aquí E es la división de un par por 2 y O transforma un impar x en (3x+1)/2. En un estado 27u − 7 con 8 | u, OEO da 27·9u/8 − 7. Cuatro bloques llevan por tanto al terminal K = 2·3^11 q − 7. En lugar de usar su propia etiqueta, se invierte la constante −7 hasta −223 ≡ 20 mod 27. La palabra que devuelve −223 a −7 tiene 16 pasos y siete impares. Para que la pendiente coincida basta tomar Y(c) = 2^17·3^4 q − 223. Los estados de las dos órbitas positivas se comprueban directamente.

* c = 393216q − 9 = 236716023 + 286654464z.
* w − c = 262043653 + 317325312z > 0.
* c ≡ 3 mod 4 evita ambas alternativas de NeighborGuard y c+2 es impar, de rango 0. c+1 ≡ −8 tanto módulo 3 como módulo 8192. c es impar y por ello exterior al resto 63484 módulo 73728.

Los dos libros del mapa abreviado F, en orden físico, son

| Origen | Palabra | Pasos | Impares | Aditivo |
|---|---|---:|---:|---:|
| Y(w) | EEEOEEEEOOOEEOEOOEOOEOOEO | 25 | 12 | 174682840 |
| Y(c) | OEOEOOEEEOEEOOEE | 16 | 7 | 28949 |

En ambos casos 2^pasos K = 3^impares origen + aditivo, K = 213284981 + 258280326z. El comprobador check.py valida la paridad de cada intercepto y la pendiente par en cada salida, además de la identidad afín en cada prefijo, sin muestrear z.

## Obligación siguiente

Outside o LocalIH en el índice original permiten usar Transfer(c). Si se acredita C(X(w)) ⇒ C(X(c)), se sigue C(Y(c)), y la confluencia da C(Y(w)). El antecedente X(c) = 710148071 + 859963392z requiere su propio enlace. No se presupone C de los enteros menores ni se cuenta una familia retirada.
