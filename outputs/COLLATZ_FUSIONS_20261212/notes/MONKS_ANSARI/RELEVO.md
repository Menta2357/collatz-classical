# RELEVO COLLATZ

## Enunciado comprobado

Para todo \(t\in\mathbb N\), sea \(u=215039+10616832t\), el índice original de F4 en la rama \(h=32t\). Existe una fuente positiva menor \(S(t)\equiv20\pmod{27}\) cuya órbita se encuentra con la de \(Y(t)=27u+20\). El encuentro vale en todo el complemento de \(t=64+1024p\) y también en la familia de F4. F4

\[
\begin{aligned}
Y(t)&=5806073+286654464t,\\
S(t)&=5511233+272097792t
     =27(204119+10077696t)+20,\\
L(t)&=871895+43046721t,\\
Y(t)-S(t)&=294840+14556672t>0.
\end{aligned}
\]

## Prueba exacta

Sea \(F(x)=x/2\) si \(x\) es par y \(F(x)=(3x+1)/2\) si \(x\) es impar. El libro \((j,s,B)\) registra \(j\) pasos abreviados, \(s\) pasos impares y el aditivo entero en \(2^j z=3^s x+B\). En el mapa ordinario, cada paso impar abreviado representa una multiplicación \(3x+1\) seguida de una división por dos, así que el mismo recorrido tiene \(j+s\) pasos y conserva el exponente de división \(j\) y el mismo aditivo.

| Recorrido hasta \(L(t)\) | Paridades abreviadas | Libro \((j,s,B)\) | Pasos ordinarios |
|---|---|---|---:|
| Desde \(Y(t)\) | \(\texttt{OEOOEOOEOOEEE / OOEE}\) | \((17,9,86581)\) | 26 |
| Desde \(S(t)\) | \(\texttt{OEOEOEEEO}\) | \((9,4,367)\) | 13 |

En \(t=0\), la iteración entera de cada palabra termina en \(871895\). Las pendientes iniciales son \(2^{17}\cdot2187\) y \(2^9\cdot531441\), respectivamente. Si se empieza con \(x+2^j d\) en vez de \(x\), después de \(i\le j\) pasos la diferencia es \(2^{j-i}3^{s_i}d\), con \(s_i\) el número de pasos impares hasta \(i\). Para \(i<j\) esta diferencia es par, lo que fuerza la misma decisión física y conserva el aditivo. En el extremo, ambas pendientes son \(43046721=3^{16}\). Se verificaron también las dos ecuaciones afines por propagación de los coeficientes de cada estado, actualizando \(B\) a \(3B+2^i\) en un paso impar y conservándolo en un paso par. [Angeltveit, §2, lemas 2.1 y 2.3](https://arxiv.org/html/2602.10466v1#S2)

Al eliminar \(L\) de los dos libros se obtiene \(256S=243Y-91\). La fuente pertenece al complemento de la familia que retira la prueba. Su índice \((S(t)-20)/27\) es \(80\bmod81\), y todos los \(u\) originales son \(65\bmod81\).

### Contraste \(t=0\) y rama de F4

Al reloj 27 de F4, el caso literal \(t=0\) da \(620716\equiv13\bmod27\), con libro \((27,15,289741037)\) y 42 pasos ordinarios. Ya al paso 22 da \(735662\equiv20\bmod27\), estrictamente por debajo de \(5806073\). En toda la rama \(t=64q\), se tiene

\[
F^{22}(Y(64q))=735662+2324522934q=2Q(q),\qquad
Q(q)=367831+1162261467q.
\]

El recorrido hasta \(2Q\) añade \(\texttt{OOOEE}\) al prefijo de \(Y\) a \(L\) y tiene libro \((22,12,4828055)\) y 34 pasos ordinarios. Un paso par de libro \((1,0,0)\) lleva de \(2Q\) a \(Q\), con reloj total 23 abreviado y 35 ordinario desde \(Y\). Se tiene \(0<2Q<Y(64q)\) y \(2Q\equiv20\bmod27\) para todo \(q\). El descenso etiquetado de F4 al reloj 27 sigue siendo válido en su guarda y está precedido por el descenso al reloj 22.

## Inducción y alcance

Escribamos \(C(x)\) cuando la órbita de \(x\) llega a 1. Un encuentro físico da \(C(Y(t))\iff C(L(t))\iff C(S(t))\), por invariancia de llegada a 1 bajo desplazamiento de la órbita. Si \(Y(t)\) fuera la menor etiqueta \(20\bmod27\) no convergente, \(S(t)\) convergería por minimalidad y el encuentro daría una contradicción. En forma de inducción fuerte sobre el valor de la etiqueta, se usa esa regla si \(x=Y(t)\) y la premisa de convergencia del complemento en cualquier otro caso. La premisa de la inducción es \(C(x)\) para etiquetas menores. [Ansari, §1](https://nntdm.net/papers/nntdm-31/NNTDM-31-3-471-480.pdf) · [Angeltveit, §2.3](https://arxiv.org/html/2602.10466v1#S2.SS3)

Al definir \(\mathcal A=\{Y(t):t\ge0\}\), queda como conjunto suficiente
\[
\{x>0:x\equiv20\bmod27\}\setminus\mathcal A.
\]
En efecto, Monks et al. prueban que toda órbita divergente o ciclo no trivial visita \(20\bmod27\). La inducción anterior restaura todas las etiquetas a partir del conjunto reducido. El encuentro da además una prueba directa de esa restauración, porque cada \(S(t)\) está en el propio complemento. [Monks et al., teorema 6.4](https://arxiv.org/pdf/1204.3904#page=22)

## Lean

La hoja comprueba el índice original, los libros abreviados, la desigualdad estricta y las clases de las dos fuentes. Formaliza la invariancia de convergencia en el encuentro, el descarte por minimalidad, la restauración de las etiquetas por inducción fuerte y el contraste de F4. La conversión a pasos ordinarios y el uso de la suficiencia de Monks están en la prueba escrita. [FuenteEtiquetada.lean](../../lean/FuenteEtiquetada.lean)

Lean 4.21.0 compiló la hoja. La auditoría de axiomas registra \(\texttt{propext}\) y \(\texttt{Quot.sound}\) para los libros y añade \(\texttt{Classical.choice}\) para la restauración de etiquetas. Coincidieron los 238 hashes de los padres antes y después de compilar la hoja. Registro Lean · Control de los padres

## Próxima obligación

Para obtener convergencia incondicional en esta rama, queda demostrar \(\forall t,\ C(5511233+272097792t)\), equivalente a \(\forall t,\ C(Y(t))\) por el encuentro. Para continuar la vía de Monks, el conjunto pendiente es el complemento explícito de \(\mathcal A\) dentro de las etiquetas. \(\texttt{LowResidual0}\) formula una obligación distinta, \(\operatorname{Transfer}(v)\) con sus guardas de admisibilidad, mientras que aquí la hipótesis de inducción es \(C(x)\) para etiquetas menores. [VecinosResiduals.lean](../../lean/VecinosResiduals.lean)

## Cierre de la ronda

La ronda de De Bono cambió el foco de prolongar la órbita desde \(Q\) a buscar hacia atrás una fuente etiquetada en un punto alcanzado por el original. Tras el contraste literal, la búsqueda usó los 17 puntos del prefijo físico y un máximo de 17 pasos inversos con pendientes enteras, y se detuvo al encontrar una fuente uniforme de nueve pasos. La prueba usa la propagación afín exacta y la verificación Lean. La búsqueda queda como evidencia de descubrimiento.
