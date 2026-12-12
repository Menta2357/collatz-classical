# RELEVO COLLATZ · D2, representante de la fila 615

## Primer bloqueo exacto

En el mismo cilindro $h=7+9m$, el cambio a
$Y(U)=2^{20}F(N)$ conserva la forma $Y(U)=27U+20$, pero fija
$U\equiv42\pmod{81}$. La primera condición de `Eligible65`
exige $U\equiv65\pmod{81}$. Por tanto, este representante queda
fuera del dominio de Base65 y no produce una nueva exclusión.
[Definición de Eligible65](../../../lean/VecinosResiduals.lean)

## Contraste y libros de entrada

Se mantuvo $N=615+20736h=145767+186624m$ y se fijó
$W=F(N)=218651+279936m$. La reducción de 38 a 20 divisiones
conserva la etiqueta de $Y$ módulo 27 porque
$2^{18}\equiv1\pmod{27}$. Al comprobar el requisito que
realmente admite el índice se obtiene

$$
Y(U)=229272190976+293534171136m,\qquad
U=8491562628+10871635968m.
$$

La pendiente de $U$ es múltiplo de 81 y el término
constante vale $42\pmod{81}$. El fallo ya aparece módulo 9.
Para el nuevo representante, $Y(U)\equiv182\pmod{243}$ da
$U\equiv6\pmod9$. La clase 65 exige $U\equiv2\pmod9$,
equivalentemente $Y(U)\equiv74\pmod{243}$. La pendiente de
$F(615+20736h)$ es múltiplo de 243, así que el fallo módulo 9
vale también antes de fijar $h\equiv7\pmod9$.

Los dos libros llegan al mismo $W$. Conservan la convención
$2^j W=3^s\,\mathrm{fuente}+B$, con reloj abreviado $j$ y
reloj ordinario $j+s$.

| Fuente | Palabra física | $(j,s,B)$ | Reloj ordinario |
|---|---|---|---:|
| $Y(U)$ | $E^{20}$ | $(20,0,0)$ | 20 |
| $N$ | `O` | $(1,1,1)$ | 2 |

Las divisiones pares se justifican por el factor $2^{20}$.
El segundo libro se verifica con la paridad impar de $N$
y $2W=3N+1$.

## Exclusiones y nivel de evidencia

Las seis exclusiones de `Base0GuardBase65Six.Remaining65`
tienen índice $65\pmod{81}$. La fase 245 añade
$t=5341+524288s$ con índice
$3062043358328+300578991243264s$, también $65\pmod{81}$.
El nuevo representante es disjunto de las siete por su
residuo 42. Esa disjunción no suple `Eligible65`.
[Seis exclusiones](../../../lean/Base0GuardBase65Six.lean#L21) · [Certificado de fase 245](../../../lean/K2DoubleShadow46R5Complement.lean#L234)

El bloqueo y los libros de entrada se comprobaron en papel
con reproducción exacta de los coeficientes. Los padres Lean
aportan la definición de elegibilidad, la cadena de la fila 615
y el certificado de fase 245. La comprobación se detiene en
la admisión, antes de buscar un puente desde $X(U)$. `restOne`
sigue pendiente globalmente.
Contraste reproducible · Salida · Recibo
