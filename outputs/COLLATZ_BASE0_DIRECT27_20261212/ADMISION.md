# Qué parte del selector directo llega a Base0

**Alcance.** Cálculo simbólico y comprobación de los coeficientes de las 27 filas con [admission.py](admission.py). Los cálculos de este documento están separados de los teoremas de Lean. Los índices son parámetros de transferencias y no una muestra de órbitas.

## Admisión exacta

Una fila fija $a=a_0+2^k q$ y $s=s_0+bq$, con $b$ impar. Las columnas de [prefixes.txt](prefixes.txt) registran $k,a_0$, orientación, palabra de X, impares y aditivo de X, palabra de Y, impares y aditivo de Y, $s_0,b$.

El [control](check.py) reconstruye los 54 recorridos. Tras $k$ pasos se obtiene $(3s+2,s)$ o el orden inverso para la fila 260. La pendiente inicial de cada brazo es múltiplo de $2^k$. Por eso la comprobación de las paridades del representante vale para toda la progresión. La comparación de residuos dos a dos prueba disjunción. Las 27 filas ocupan 124 de las 1024 fases binarias antes de exigir admisión y salida.

En las 27 filas y en $a=15+32j$ se cumple
$$
\operatorname{LowRank}(a)\land\operatorname{Eligible0}(a)\land\neg\operatorname{Removed}(a)
\quad\Longleftrightarrow\quad 3\nmid(a+1).
$$
En efecto, para demostrar que $z_0+Dt$ nunca pertenece al resto $r$ módulo $m$ basta comprobar que $\gcd(D,m)$ no divide $z_0-r$. Los datos de cada fila excluyen $a\equiv28\pmod{32}$, $2^{14}\mid a+2$ y $2^{13}\mid a+1$. Para la primera exclusión se usa [support32](../COLLATZ_BASE0_W768_FULL_20261212/CollatzResidualBase0W768Complete.lean#L20). Para las dos guardas de vecinos se usan condiciones necesarias que fallan uniformemente.

* Si $a=4z$, una guarda exigiría que $9z+1$ fuera múltiplo de 8 o congruente con 2 módulo 16.
* Si $a=4z+1$, la otra exigiría que $81z+25$ fuera múltiplo de 128 o congruente con 32 módulo 256.

En ambas alternativas la primera condición corresponde a un exponente positivo de 4 y la segunda al exponente cero. Sólo falta la condición ternaria de [Eligible0](../COLLATZ_FUSIONS_20261212/lean/VecinosResiduals.lean#L12). En la familia exterior son exactamente $a\equiv15,79\pmod{96}$. Ninguno de los 27 prefijos tiene resto 15 módulo 32.

## Todas las longitudes finitas se realizan en cada fila

Para cualquier $h\ge0$ elija $c_*=3$ si $h$ es par y $c_*=1$ si es impar. La congruencia

$$
q\equiv b^{-1}(2^h c_* -s_0-1)\pmod{2^{h+2}}
$$

tiene una única solución modular porque $b$ es impar. Equivale exactamente a $s+1=2^h c$ con $c$ impar y $3^h c\equiv3\pmod4$. En efecto, $3^h$ es su propia inversa módulo 4. Al pasar al módulo $3\cdot2^{h+2}$ sobreviven exactamente dos de los tres levantamientos, porque $2^{k+h+2}$ es una unidad módulo 3 y sólo se descarta un valor de $a+1$ módulo 3. Así, **cada una de las 27 filas aporta dos progresiones infinitas nuevas por cada longitud finita**. La longitud exacta distingue entre sí las familias de una misma fila. El algoritmo elige un representante de las dos progresiones válidas sin recorrer órbitas.

## Costes de la salida directa

Sea $d=3^h c$. Sobre los dos estados $3s+2$ y $s$, los $h$ pasos impares sucesivos llevan a $3d-1$ y $d-1$. Si $d\equiv3\pmod4$, el primero ejecuta EE y el segundo EO. Ambos llegan a $(3d-1)/4$. Los libros del sufijo son respectivamente
$$
(h+2,h,3^h-2^h),\qquad(h+2,h+1,3^{h+1}-2^h).
$$
Se permutan los brazos en la fila de orientación inversa. Para cada prefijo $(k,o,B)$ y su sufijo de $l$ impares, el libro compuesto en el original conserva
$$
(k+h+2, o+l,3^lB+2^k(3^l-2^h)).
$$
En la primera fila, con $a=19$, $X=59$ y $Y=533$, los dos extremos se encuentran en 38 tras siete pasos. Con $h=30$ la construcción da $a=113259878323+412316860416t$ y el encuentro en $41229699201953462+150094635296999121t$ tras 37 pasos. Véanse [h=0](DIRECT_H0.log) y [h=30](DIRECT_H30.log), reproducibles con `python3 -IB admission.py 0` y `python3 -IB admission.py 30`.

El argumento selecciona parámetros para cada longitud. No fuerza la salida favorable de una semilla prefijada. En particular, no se retira la fase $d\equiv1\pmod4$ con esta regla.

## Contabilidad independiente de las guardas

Se cuentan índices $a$ dentro de todos los naturales. En una fila de ancho $2^{-k}$, las dos progresiones admisibles de longitud $h$ tienen juntas proporción $2/(3\cdot2^{k+h+2})$. Al sumar sobre $h\ge0$ se obtiene $1/(3\cdot2^k)$. El paso al límite se justifica porque $h\ge H$ obliga a $s+1\equiv0\bmod 2^H$, una sola clase de $q$ módulo $2^H$ por fila. El resto de la suma queda acotado por $2^{-H}\cdot124/1024$.

Por tanto las salidas directas retiran $124/(3\cdot1024)=31/768$ y la clase exterior retira $2/96=16/768$. La diferencia entre los dominios antiguo y nuevo tiene proporción natural **$47/768$ de todos los índices $a$**. Se cuentan obligaciones lógicas de la formulación W768. Esta cifra no mide semillas que llegan a 1, ni la fracción resuelta de la conjetura. El recuento es una deducción en papel.

El [replay independiente](replay.py) recompone los costes y valida la paridad de los dos levantamientos en todos los prefijos para $h=0$ y $30$. Comprueba la pendiente y la ordenada en cada paso. Para el ejemplo $a=19$ da $128\cdot38=81\cdot59+85=9\cdot533+67$.

**Control del complemento.** La progresión $a=6+96j$ sigue en la premisa. Se tiene $a+2=8(1+12j)$, $a+1\equiv1\bmod3$ y $a\equiv2\bmod4$, así que el rango es 3 y las dos guardas de vecinos fallan. Su clase 6 módulo 32 evita tanto la antigua exclusión como la fase 15 y las 27 filas. Esto identifica una obligación que permanece en el enunciado, sin afirmar que falle su transferencia.
