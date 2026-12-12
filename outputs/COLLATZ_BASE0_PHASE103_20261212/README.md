# Base0 · Orden 10, fase 3

Para todo entero $z\ge 0$, sean $t=3692+4096z$ y $w=63484+73728t$. Con $X(i)=3i+2$, $Y(i)=27i+20$ y $C$ la llegada a 1, [underIH](Base0Phase103.lean#L149) demuestra

$$\mathrm{LocalIH}(t)\quad\Longrightarrow\quad (C(X(w))\Rightarrow C(Y(w))).$$

[phase_iff](Base0Phase103.lean#L41) identifica exactamente esta progresión con la parte del productor histórico de resto 620 módulo 1024 donde $1884+2187t=2^{10}d$, $d$ impar y $\sigma(3^8d)=3$. La reserva del pivote queda libre.

## Alcance e integración

La prueba de Nexo en [Base0Reserve15Whole](Base0Reserve15Whole.lean) trata $t=104451692+2^{28}r$ con $r\ge 0$. Al poner $z=25500+65536r$, las seis palabras físicas de esa solución se recuperan como especialización de la fase completa. La [rama vecina](CollatzResidualBase0Phase103.lean#L40) corresponde a $r=4+2^{25}(2j+1)$. Tiene reserva exactamente 15 y queda fuera de la progresión original $r=4+2^{162}j$.

[convergence_iff_remaining](CollatzResidualBase0Phase103.lean) conserva la equivalencia del proyecto con dos obligaciones. Se retira de Remaining0 la unión de esta fase y las exclusiones previas. Remaining65 sigue siendo literalmente CollatzResidualP2H0.Remaining65. Las dos obligaciones siguen abiertas. La fase contiene 65536 clases módulo $2^{28}$, entre ellas clases ya cubiertas. Esta cuenta no mide un incremento de cobertura ni una densidad orbital.

## Cómo se conserva el origen

Sea $v=12936651+14348907z$, $i=34033404+37748736z$, $a=627+729t$ y $S=76575161+84934656z$. La prueba [two_links](Base0Phase103.lean#L137) usa solamente las transferencias en $i,a$. Ambos índices son positivos, menores que $w$, admisibles y exteriores al resto 63484 módulo 73728. Esto permite obtener sus transferencias tanto de la inducción local como de la hipótesis Outside recuperada desde el residual.

Cada fila indica un recorrido físico desde su propia entrada $x$ hasta $y$, con $2^n y=3^o x+B$. Se usa $F(x)=x/2$ si $x$ es par y $F(x)=(3x+1)/2$ si es impar.

| Inicio | Destino | Pasos $n$ | Impares $o$ | Aditivo $B$ |
|---|---|---:|---:|---:|
| X(w) | X(v) | 25 | 13 | 128486974 |
| X(i) | S | 2 | 1 | 2 |
| S | X(v) | 20 | 12 | 7237079 |
| Y(i) | Y(v) | 22 | 13 | 275300744 |
| X(a) | Y(v) | 12 | 11 | 176123 |
| Y(w) | Y(a) | 13 | 4 | 5080 |

La primera confluencia transporta la convergencia de X(w) a X(i). Tras la transferencia en i, la segunda la lleva de Y(i) a X(a). La transferencia en a y el último recorrido justifican la convergencia de Y(w). Cada confluencia usa su propio reloj. La prueba evita exigir que coincidan los dos extremos anteriores separados por 14.

## Reproducción

Conservar junto a esta carpeta el [paquete de dependencias](../COLLATZ_FUSIONS_20261212). Desde aquí, con Python 3.10 o posterior, ejecutar `python3 verify.py` para comprobar las huellas, la aritmética inversa de la reserva 15, los coeficientes afines de la fase completa y los imports. El archivo `libros.json` contiene los coeficientes de reserva 15. El control de la fase comprueba también su especialización a esos datos.

Con Lean 4.21.0 disponible, `python3 verify.py --lean` reconstruye las dependencias necesarias en una carpeta temporal y ejecuta las dos auditorías. La verificación local reutilizó las dependencias ya compiladas y reimportó las hojas por separado. Los recibos [de reserva 15](RECIBO_RESERVA15.txt) y [de la fase](RECIBO.txt) incluyen las huellas locales de los objetos. Se publican las fuentes, sin los binarios.
