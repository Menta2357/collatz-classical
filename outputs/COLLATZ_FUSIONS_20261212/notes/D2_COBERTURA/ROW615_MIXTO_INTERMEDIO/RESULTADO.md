# RELEVO COLLATZ · BLOQUEADO

## Enunciado e hipótesis

En la fila 615, se conserva el original $U$, con $a=3287$,
$m=3r$, $h=7+27r$ y $W=218651+839808r$. El primer brazo
fijado entrega $C(Y(q))$ desde $C(X(U))$ mediante
$q=3^5\cdot2^{3272}W$. El contraste fijó una sola palabra
desde ese punto, `EEOEEEO`, y leyó su salida como $X(p)$.
Se obtiene para todo el cilindro

$$
p=3^9\cdot2^{3265}W,\qquad
F^7(Y(q))=X(p),\qquad 0<p<q<U.
$$

Con la inducción local de `LowResidual0` en los índices
elegibles de rango bajo menores que $U$, el segundo salto
queda justificado en la dirección
$C(Y(q))\Rightarrow C(X(p))\Rightarrow C(Y(p))$.
El regreso desde ese último punto queda bloqueado para
libros físicos uniformes hacia $W$.
[Primer brazo fijado](../ROW615_MIXTO_TERMINAL/RESULTADO.md)

## Libro y precio

Dos pasos pares llevan $Y(q)=3^8\cdot2^{3272}W+20$ a
$3^8\cdot2^{3270}W+5$. El siguiente impar y tres pares dan
$3^9\cdot2^{3266}W+1$. El último impar da
$3^{10}\cdot2^{3265}W+2=X(p)$. Los coeficientes aseguran
las paridades en todo el cilindro. La identidad del libro es
$2^7X(p)=3^2Y(q)+76$.

Como $128p=81q$, la nueva transferencia usa un índice
estrictamente menor que $q$ y que $U$, con precio
$Y(p)<Y(q)<Y(U)$. Además, $p\equiv0\pmod{24}$.
Así $p+2$ tiene rango uno y $p+1$ evita los divisores
3 y 8192. En la primera alternativa de `NeighborGuard`,
$p=4b$ fuerza $b$ par y $9b+1$ impar, en contradicción
con $9b+1=2\cdot4^k c$. La segunda requiere
$p\equiv1\pmod4$. Esto prueba `Eligible0`.

| Fuente | Extremo | Libro $(j,s,B)$ | Reloj ordinario |
|---|---|---|---:|
| $X(U)$ | $X(q)$ | $(15,9,70639)$ | 24 |
| $Y(q)$ | $X(p)$ | $(7,2,76)$ | 9 |
| $Y(U)$ | $W$ | $(3287,1,1)$ | 3288 |

Cada libro conserva su propia fuente y aditivo. Las
transferencias en $q$ y $p$ son implicaciones de convergencia.

## Primera falsación y próximo paso exacto

El regreso requeriría obtener $C(W)$ desde $C(Y(p))$, para
transportarlo a $C(Y(U))$ por el libro fijado. Las pendientes
de $Y(p)$ y $W$ son $2^{3272}3^{20}$ y $2^7 3^8$.
Igualar dos salidas físicas uniformes fuerza

$$
j_{Y(p)}-j_W=3265,\qquad s_W-s_{Y(p)}=12.
$$

La pendiente de salida desde $W$ debe ser entera, de modo
que $j_W\le7$. Por tanto, $12\le s_W\le7$ sería necesario.
Este es el primer bloqueo del retorno. El libro directo
$Y(p)\to W$ queda también descartado bajo cualquier
restricción afín adicional, porque las pendientes, tras
cancelar su factor común de refinamiento, exigirían
$20+s=8$.

Para retomar esta etiqueta mediante un encuentro físico,
un refinamiento $r=r_0+d t$ tendría que satisfacer
$\nu_2(d)\ge5$ y realizar los dos relojes e impares
de la igualdad anterior. Con los aditivos respectivos,
las constantes de salida tendrían que coincidir. La
obligación pendiente es $C(Y(p))\Rightarrow C(W)$.

## Evidencia y alcance

Prueba en papel y reproducción local por aritmética exacta
de los coeficientes. El chequeo reutiliza el primer brazo.
El resultado conserva las premisas `restOne` y `smaller`
de la tabla D2 y la retirada de `bridgeM`. La prueba local
usa sólo las dos instancias menores en $q$ y $p$.
El residual Base65 vigente sigue siendo el de P2–H0.
Cero exclusiones nuevas.
[Tabla D2](../../../lean/CoberturaD2RestOneTable.lean) · [Residual vigente](../../../lean/CollatzResidualBase0Gap7.lean) · Contraste · Salida · Recibo
