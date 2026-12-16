# RELEVO COLLATZ · Ocupación después de un tramo adicional

**Delta en papel.** En las progresiones largas de BANDA se puede retener, con pérdida \(O(x^{-\eta})\) en el defecto, un conjunto explícito de palabras de primer aterrizaje. Para cada palabra retenida, casi toda su masa se desintegra por un segundo tramo de \(k=\lfloor\log_2 x/16\rfloor\) pasos Syracuse, con \(1.9k\le A_v\le2.1k\) pasos Terras. Cada tramo lleva a una progresión explícita en \([x^{24/25},x^{99/100}]\), con \(\gg x^{47/80}\) puntos. El margen en el horizonte de F5 después de ese tramo es al menos \(\lfloor k/2\rfloor-16\) pasos Terras por encima del certificado habitual del nuevo destino. [BANDA](../BANDA/RELEVO_COLLATZ.md) · F5

**Primer bloqueo.** Falta acotar, con pesos \(\beta_{w,j}2^{-A_v}\), la ocupación de los nuevos destinos que siguen sin llegar a 1 después de \(8\lceil\log_2 z\rceil+\lfloor k/2\rfloor-16\) pasos Terras. Una estimación \(o(1)\) para ese promedio basta para reducir a cero el defecto de la banda superior. El relevo da también el horizonte exacto dependiente del predecesor, con una identidad para el defecto.

## Palabras de primer aterrizaje retenidas

Conservamos \(\alpha=1001/1000\), los dos anillos de Tao \(I_j(x)=[x^{\alpha^j},x^{\alpha^{j+1}}]\cap(2\mathbb N+1)\), su masa \(Z_j=\sum_{N\in I_j(x)}1/N\) y el peso original \(1/(NZ_j)\). En \(B_x=(x/2,x]\cap(2\mathbb N+1)\) usamos el catálogo reunido \(S_x^\cup\) de F5. BANDA prueba que para \(x\ge 2^{16}\) cada primer aterrizaje real en \(E_x=B_x\setminus S_x^\cup\) procede del complemento de Lau. El defecto \(D_j(x)\) sigue incluyendo el horizonte ordinario \(4k\) de primer paso hasta ese impar, con \(k\) como arriba. [BANDA, separación de Lau](../BANDA/RELEVO_COLLATZ.md#dominio-y-separación-exacta-de-lau)

Sea \(h=\lfloor\log_2 x/64\rfloor\). Retenemos las palabras \(w=(a_1,\ldots,a_s)\) de BANDA con \(|J_{w,j}|\ge x^{3/4}\), \(1\le s\le h\) y \(A_w=\sum_i a_i\le3h\). Denotamos este conjunto por \(\mathcal W_j(x)\). El recorte de celdas cortas se toma del relevo anterior. Para justificar el nuevo recorte, la aproximación geométrica verificada allí para los primeros \(k\) pasos en los anillos completos también vale, por proyección, para los primeros \(h\) pasos. La estimación exponencial para la suma da \(1.9h\le A_h\le3h\) salvo masa \(O(x^{-\eta})\). Con la identidad afín y \(3^5<2^8\),

$$
\operatorname{Syr}^h(N)\le 2^{-3h/10} x^{\alpha^3}+3^h
       =O\big(x^{\alpha^3-3/640}+x^{1/40}\big)<x
$$

para \(x\) suficientemente grande, pues \(\alpha^3-3/640<1\). Entonces el primer paso ocurre en \(s\le h\) y \(A_w\le A_h\). La masa de defecto que puede perderse es a lo sumo la masa de los originales excepcionales en el anillo completo. Con el peso \(\beta_{w,j}\) de BANDA,

$$
D_j(x)=\sum_{w\in\mathcal W_j(x)}\beta_{w,j}(x)d_{w,j}(x)
       +O(x^{-\eta_0})
$$

para algún \(\eta_0>0\). La estimación de BANDA suma errores absolutos por celda y por ello se puede restringir a las palabras retenidas. Aquí \(d_{w,j}\) es la fracción armónica de \(E_x\) dentro de \(C_{w,j}=J_{w,j}\cap(c_w+2\cdot3^s\mathbb Z)\). [Tao v7, proposición 1.9](https://arxiv.org/html/1909.03562v7#S1.SS2) · [BANDA, pesos y error](../BANDA/RELEVO_COLLATZ.md#presupuesto-sobre-progresiones-largas) · [Relevo inicial, aproximación geométrica](../RELEVO_COLLATZ.md#prueba-del-adaptador)

## Residuo y peso del tramo siguiente

Fijamos una palabra retenida \(w\). Probamos sobre su progresión completa, con peso relativo \(1/y\), las palabras \(v\) de longitud \(k\) con \(1.9k\le A_v=\sum_{\ell=1}^k v_\ell\le2.1k\); llamamos \(\mathcal V(x)\) a ese conjunto. Cada \(v\) impone exactamente una clase impar módulo \(2^{A_v+1}\) en \(y\). La clase impar de \(C_{w,j}\) tiene módulo \(2\cdot3^s\). Las dos condiciones se combinan en una única clase módulo \(2^{A_v+1}3^s\), pues coinciden en la paridad y \(3^s\) es coprimo con \(2^{A_v+1}\). La aplicación afín

$$
F_v(y)=\frac{3^k y+B_v}{2^{A_v}}
$$

lleva esa clase, recortada a \(J_{w,j}\), biyectivamente a

$$
C'_{w,v,j}=F_v(J_{w,j})\cap(c'_{w,v}+2\cdot3^{s+k}\mathbb Z).
$$

Cada punto \(z\) de esta progresión recupera un único \(y\) en la celda original y, luego, el original \(N\) del anillo mediante \(N=(2^{A_w}y-B_w)/3^s\). Desde \(N\), el reloj Syracuse es \(s+k\), el Terras es \(A_w+A_v\), el ordinario es la suma de ambos y el aditivo entero es \(3^kB_w+2^{A_w}B_v\). La misma \(z\) puede aparecer con otros registros y cada preimagen conserva su peso. [BANDA, identidad de clases](../BANDA/RELEVO_COLLATZ.md#desintegración-exacta-por-prefijos) · [DEFECTO, inducción de valuaciones](../DEFECTO/RELEVO_COLLATZ.md#prueba-de-la-ley-de-aterrizaje-por-bandas-diádicas)

Por Abel, la fracción armónica de \(C_{w,j}\) que realiza \(v\) es

$$
2^{-A_v}+O\!\left(\frac{2\cdot3^s}{|J_{w,j}|}\right).
$$

En efecto, la integral principal sobre \(J_{w,j}\) es la misma y el módulo se multiplica por \(2^{A_v}\). El error de cada suma armónica es \(O(1/x)\) y el denominador es \(\asymp |J_{w,j}|/(x\cdot 2\cdot3^s)\). Hay a lo sumo \(2^{\lfloor2.1k\rfloor}\) palabras en \(\mathcal V(x)\). Con \(3^s\le x^{1/40}\) y \(|J_{w,j}|\ge x^{3/4}\), el error agregado por celda es \(O(x^{-19/32})\). La suma de \(2^{-A_v}\) en \(\mathcal V(x)\) es \(1-O(e^{-ck})\) por la estimación exponencial de la suma de geométricas de media 2. Así, la pérdida por descartar los demás tramos está acotada por una potencia negativa de \(x\) en cada celda. La estimación jamás requiere equipar las valuaciones de la subley condicionada a \(G^c\).

## Horizonte recuperado y estimación de reducción

Sea \(\ell(u)=\lceil\log_2 u\rceil\) y \(t_{\mathrm T}(u)\) la primera visita a 1 en pasos Terras, con \(+\infty\) si no existe. En una rama \(v\in\mathcal V(x)\), \(z=F_v(y)\) y \(B_v/2^{A_v}\le 3^k\). Las desigualdades \(3/2<\log_2 3<8/5\) dan, para todo \(y\in J_{w,j}\) y \(x\) suficientemente grande,

$$
\frac{x}{2}\,2^{-0.6k}\le z\le 2x\,2^{-0.3k},
\qquad x^{24/25}\le z\le x^{99/100}.
$$

El término aditivo es menor que el término lineal para \(x\) grande, incluso usando la cota inferior de éste. Por la misma razón, \(\log_2(y/z)\ge A_v-k\log_2 3-1\). Al pasar a techos,

$$
8\ell(y)-A_v-8\ell(z)
 \ge 7A_v-8k\log_2 3-16
 \ge \tfrac{k}{2}-16 .
$$

La longitud de \(F_v(J_{w,j})\) es al menos \(x^{3/4}2^{-0.6k}\ge x^{57/80}\), y el módulo nuevo es a lo sumo \(2x^{1/8}\), luego el número de puntos de la progresión es \(\gg x^{47/80}\).

Puesto que \(z>1\) y 1 es fijo en Syracuse, el tramo desde \(y\) hasta \(z\) no ha llegado ya a 1. Se cumple \(t_{\mathrm T}(y)=A_v+t_{\mathrm T}(z)\), también si el tiempo es infinito. Así, el evento exacto que se mide en \(C'_{w,v,j}\) es

$$
\mathcal E^*_{w,v,j}
 =\{z:\ t_{\mathrm T}(z)>8\ell(F_v^{-1}(z))-A_v\}.
$$

Sea \(d^*_{w,v,j}\) su fracción armónica dentro de \(C'_{w,v,j}\). El peso \(1/y\) en la rama se transforma en un múltiplo de \(1/(z-B_v/2^{A_v})\). Como \(z\ge x^{24/25}\) y \(3^k\le x^{1/10}\), la fracción transformada difiere de \(d^*_{w,v,j}\) en \(O(x^{-43/50})\) de manera uniforme. Combinando con los errores de selección y de las progresiones,

$$
\boxed{\displaystyle
D_j(x)=\sum_{w\in\mathcal W_j(x)}\beta_{w,j}(x)
                \sum_{v\in\mathcal V(x)}2^{-A_v}d^*_{w,v,j}(x)
        +O(x^{-\eta_1}) .
}
$$

Aquí \(\eta_1>0\). Con \(\theta_k=\lfloor k/2\rfloor-16\) para \(k\ge32\), se puede sustituir \(d^*_{w,v,j}\) por una cota superior \(d^+_{w,v,j}\), la fracción armónica en \(C'_{w,v,j}\) con \(t_{\mathrm T}(z)>8\ell(z)+\theta_k\). En particular, el certificado habitual \(z\in S_x^\cup\) ya basta para certificar \(y\) por concatenación. El horizonte ampliado \(\theta_k\) se mide mediante recorridos reales y conserva el criterio de F5 en \(y\). Lo pendiente es probar

$$
\sum_{w\in\mathcal W_1(x)}\beta_{w,1}(x)
                \sum_{v\in\mathcal V(x)}2^{-A_v}d^+_{w,v,1}(x)=o(1)
$$

en la cadena de interés, o estimar directamente el promedio exacto con \(d^*\). El conteo acumulado de Lau permanece disponible y carece aquí del control sobre estas progresiones e intervalos. F5, horizonte del sufijo · [Lau, corolario 1.2](https://hexagonmath.org/pdf/2610.00249v2#page=1)

## Comprobación exacta breve

Se eligió \(x=2^{4096}\), \(w=(2)^{16}\) y \(v=(2)^{256}\), donde el exponente de una palabra indica repetición. Con \(s=16,\ k=256\) y \(u=\lfloor(x-1)/(2\cdot3^s4^k)\rfloor\),

$$
N=1+2\cdot4^{s+k}u,\qquad
y=1+2\cdot3^s4^ku,\qquad
z=1+2\cdot3^{s+k}u.
$$

Se verificaron \(x^\alpha<32x<N<128x<x^{\alpha^2}\), \(7x/8<y\le x\), y que el impar anterior a \(y\) supera \(x\). El intervalo \([7x/8,x]\) está dentro de \(J_{w,1}\), usando el inverso \(1+(4/3)^s(y-1)\) y \(64<(4/3)^{16}<128\). Todas las valuaciones de ambos bloques son exactamente 2, por la forma \(1+2\cdot3^i4^{s+k-i}u\) de los estados.

| Tramo | Syracuse | Terras | Ordinario | Aditivo entero |
|---|---:|---:|---:|---|
| \(N\to y\) | 16 | 32 | 48 | \(4^{16}-3^{16}\) |
| \(y\to z\) | 256 | 512 | 768 | \(4^{256}-3^{256}\) |
| \(N\to z\) | 272 | 544 | 816 | \(4^{272}-3^{272}\) |

El aditivo total es \(3^{256}B_w+4^{16}B_v\). La comprobación dio \(\ell(y)=4096,\ \ell(z)=3990\), con margen \(8(4096-3990)-512=336\). Verifica los dos tramos, los relojes y la holgura en el catálogo, con el final en \(z\).

## Recibo

- **De Bono, blanco y negro.** Objetivo fijo en el defecto de la banda superior y los denominadores originales. El contraste puntual comprueba que la rama retenida se realiza físicamente y que el gasto Terras cabe en la holgura de escalas.
- **Rojo, verde y amarillo.** Se consideró controlar primero todas las progresiones de BANDA o avanzar por un tramo de valuaciones explícitas. El segundo camino permite calcular el residuo, el peso y el horizonte restante. El presupuesto de ocupación recae en progresiones de escala menor.
- **Azul.** Identidad y criterio suficiente en papel, con comprobación racional e índices enteros. Se reutiliza la firma compilada de R21 para el certificado de F5. El nuevo promedio sigue abierto y carece de formalización nueva. Se mantienen NO_DENSITY_THEOREM, NO_RHO_CERTIFICATE, NO_ALMOST_ALL y NO_GLOBAL_COLLATZ_CLAIM para el objetivo de F5.
- Fuentes locales fijadas por SHA-256. BANDA e944075a28f8204f502f667bc93360380ae32e9f2e4128d86d468a706c317d44. Relevo inicial 1728a119e1007f5758cd386cb9f96dba95810828f0fe6ed1049b7897b04f8a7c. F5 e9b73cfa2f7cdf992793e4181b3a15b59bf863e7481893bcfaad63302bea8e4d.
