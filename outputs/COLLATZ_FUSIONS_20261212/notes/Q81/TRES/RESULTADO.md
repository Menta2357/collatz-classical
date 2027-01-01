# Primera valoración 3 después del corte 90

Se fija el libro histórico `Segment N Y j S C`, el pivote $Q$, y una primera arista física de valoración 3 desde $Y$. Las cotas del clasificador son $2048\le N$, $8N\le Q$, $25N<Y$ y $4Y<101N$. La fase de entrada es $Y\equiv20\pmod{27}$.

| Continuación física desde $Y$ | Resultado |
|---|---|
| $(3,3)$ o $(3,1,3)$ | Fase $2\bmod9$ y extremo bajo $8N$. Se obtiene descenso o entrada B8 con libro absoluto y rango menor respecto de $Q$. |
| $(3,b)$ con $b\ge4$ o $(3,1,c)$ con $c\ge4$ | Extremo bajo $3N$ y por debajo de $Q$. Se aplica el consumidor certificado bajo tres veces $N$. |
| $(3,2,2^d,c)$ con $d\ge0$ y $c\ge3$ | La racha física maximal de doses termina. Su extremo anterior a $c$ es a lo sumo el corte de $(3,2)$, y la ruptura fuerte lleva bajo $3N$. |
| $(3,2,2^d,1)$ con $d\ge1$ | El extremo tiene fase $2\bmod9$ y está bajo $8N$. Se obtiene descenso o entrada B8 con rango menor respecto de $Q$. |

El clasificador devuelve exactamente tres formas de frontera pendiente. Sus aristas físicas y libros absolutos se conservan explícitamente.

| Palabra | Libro local | Libro absoluto |
|---|---|---|
| $(3,1,1)$ | $(3,5,49)$ | $(j+3,S+5,27C+2^S\cdot49)$ |
| $(3,1,2)$ | $(3,6,49)$ | $(j+3,S+6,27C+2^S\cdot49)$ |
| $(3,2,1)$ | $(3,6,65)$ | $(j+3,S+6,27C+2^S\cdot65)$ |

Para la familia histórica $t=1007683442+2^{31}k$, estas formas se realizan en $k\equiv12\pmod{32}$, $k\equiv28\pmod{64}$ y $k\equiv4\pmod{64}$, respectivamente. Esas realizaciones se contrastaron con aritmética exacta fuera de Lean. Los tres extremos superan $9N$. La palabra $(3,2,1)$ restaura la fase $20\bmod27$ y reduce la altura frente a $Y$, mientras el extremo sigue sobre el $Q$ histórico.

La decisión de De Bono fue agotar el banco físico de doses y cobrarlo antes de intentar reducir el rango. El contraste preseleccionado conservó las tres fronteras reales. Se distingue cada descenso o reentrada tipada de una obligación que permanece abierta. El módulo importa padres sellados y no usa una hipótesis de activación universal.

La compilación con un hilo y la importación separada verificaron `classify`. La auditoría registró `propext`, `Classical.choice` y `Quot.sound`. El recibo coteja las huellas de padres, fuente y objeto.

[Módulo](../../../lean/Q81R5FirstThree.lean) · Auditoría · Recibo
