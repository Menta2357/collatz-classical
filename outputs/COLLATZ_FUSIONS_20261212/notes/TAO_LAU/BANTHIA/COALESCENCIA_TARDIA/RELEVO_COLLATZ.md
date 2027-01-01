# RELEVO COLLATZ · BLOQUEADO

**Tao–Lau × Banthia.** La garantía localizada de Banthia cuenta originales rápidos hacia 1. En las dos fibras vivas que alimentan \(C_{>J}^{D}\), todos los originales están fuera de ese conjunto rápido por una separación estricta de plazos. La cota localizada, por sí sola, permite productos de masas de orden constante. La desintegración previa sí permite pagar un tramo adicional del término tardío y todas las uniones con una rama de poca masa. Queda una desigualdad necesaria y suficiente sobre las uniones restantes. [Banthia, alcance y recibo](../RESULTADO.md) · [Primer encuentro](../../FRANJA_SEIS/COALESCENCIA/RELEVO_COLLATZ.md)

## Alcance del certificado y separación de plazos

El recibo Lean 4.21 verifica que \(\operatorname{LocalFifths.count\_bound}\) convierte una hipótesis local de la forma

$$
\#\{n<M:M<5n,\ G(n)\}\ge \lfloor M/D_B\rfloor
\quad\text{para todo }M
$$

en una cota inferior del conteo acumulado de \(G\). La sustitución de Banthia en el informe previo toma \(D_B=2^{2^{2560}}\) y \(G=G_B\), los originales impares con llegada efectiva a 1 dentro de los plazos del autor. Aquí se usa sólo su plazo ordinario \(\lfloor10.42818\log N\rfloor\). La sustitución externa se toma del cotejo del informe previo. El certificado Lean local es el consumidor del conteo, y la presente comparación de relojes es en papel. [Firma de LocalFifths](../../../../lean/LocalFifths.lean#L35) · Recibo de importación · [Sustitución de Banthia](../RESULTADO.md#sustitución-matemática-con-fuente-externa)

Fijamos \(k(X)=k(Y)\), \(J=\lfloor(7/6)\log_2 X\rfloor\), y la cohorte original \(I_1(X)\), con \(\omega_N=1/(NZ_1(X))\). Se mantienen \(m_\ell\), la masa de cada banda antes del filtro de supervivencia, y los timeouts de entrada y sufijo. En un sumando tardío, \(\chi_{\ell,t}(u)=1\) exige que el estado común \(u\) siga vivo hasta la lectura \(q_\ell=8\ell-1\) y termine en \(D\). Por la equivalencia física de la franja, cualquier original de cualquiera de sus dos fibras vive hasta \(q_\ell\) y satisface \(t_{\mathrm T}(z)>8\ell\). El mismo original cumple \(t_{\mathrm T}(N)=A(N)+t_{\mathrm T}(z)>8\ell\).

En las palabras retenidas \(z\ge X^{24/25}\) para \(X\) grande y \(N\le X^{\alpha^2}\), con \(\alpha=1001/1000\). Así,

$$
t_{\mathrm T}(N)>8\ell
 \ge 8(24/25)\log_2 X
 > 10.42818\,\alpha^2\log X
 \ge 10.42818\log N .
$$

Se usó \(10.42818\,\alpha^2(7/10)<8(24/25)\) y \(\log 2<7/10\). El tiempo ordinario es al menos el Terras y conserva la primera llegada. En consecuencia, incluso antes de imponer el filtro \(G^c\) de Lau, las dos fibras del producto tienen intersección vacía con \(G_B\). Si se restringe \(G_B\) a una de esas fibras, su conteo es cero y la hipótesis localizada falla para \(M\ge D_B\), donde \(\lfloor M/D_B\rfloor\ge1\). El conteo de Banthia aporta certificados de otros originales hacia 1. Deja indeterminado el reparto de la masa restante entre estas dos fibras. [Rango de los segundos destinos](../../OCUPACION_LARGA/RELEVO_COLLATZ.md#horizonte-recuperado-y-estimación-de-reducción) · [Ventana física](../../FRANJA_SEIS/AGREGACION/RELEVO_COLLATZ.md#hipótesis-y-tiempo-de-lectura)

## Contraste de la inferencia

**Distribución abstracta.** Tomemos \(G_*=\{n:n\equiv1\bmod4\}\). Satisface la hipótesis localizada para todo \(D_B\ge16\). Para \(M<D_B\) el lado derecho es cero. Para \(M\ge D_B\) la progresión en \((M/5,M)\) tiene al menos \(M/5-1\ge M/16\) puntos. Esta prueba conserva la condición para todo \(M\).

Para \(X=2^{64r+8}\), \(Y=X-1\), y \(r\) grande, conservamos el anillo común de originales y su peso \(1/(NZ_1(X))\), con \(k(X)=k(Y)\). En un modelo de masas, asignamos los originales \(3\bmod8\) y \(7\bmod8\), todos en \(G_*^c\), a dos ramas distintas de una sola banda con \(\ell=\lfloor(49/50)\log_2 X\rfloor\). Sus pesos \(a_X,b_X\) tienden ambos a \(1/4\), por sumación armónica en las clases módulo 8 y el denominador impar completo. El recorte de \(I_1(X)\cap I_1(Y)\) sólo altera un término \(o(1)\). Tomamos \(m_\ell=a_X+b_X\).

Se pueden repartir los originales de cada rama entre \(\lfloor X^{9/10}\rfloor\) etiquetas iniciales de la banda con peso máximo \(O(X^{-9/10})\), asignando cada peso al grupo que lleve menos masa. El exceso sobre el promedio queda acotado por el mayor peso individual. Conservamos esas etiquetas separadas hasta \(J'=\lfloor(19/16)\log_2 X\rfloor\). Después se reúnen dentro de cada rama mediante árboles abstractos de dos entradas por estado. Entre \(J'\) y \(q_\ell-1\) sobran más de \(6\log_2 X\) niveles, frente a los \(O(\log X)\) niveles necesarios para esos árboles, que son a lo sumo \(\lceil\log_2\lfloor X^{9/10}\rfloor\rceil\) por rama. En \(q_\ell-1\) colocamos las dos masas en \(16\) y \(5\), con unión a \(8\in D\) en \(q_\ell>J'\) y sin timeouts. Ese último producto por sí solo aporta

$$
\frac{2a_Xb_X}{a_X+b_X}\longrightarrow\frac14 .
$$

El modelo cumple el conteo local, los pesos por originales y la separación de las ramas hasta el tramo tardío. Sus árboles internos son etiquetas abstractas. El resultado refuta la inferencia desde esos datos de conteo y masa, y deja abierta la realización aritmética de una concentración tardía de ese tamaño.

**Evidencia física reutilizada.** COALESCENCIA verificó dos originales distintos que llegan a las preimágenes vivas \(83320\) y \(27773\), se unen en \(41660\) al paso 8 y llegan a \(5\in D\) con el reloj exigido. Ese recibo acredita una creación real de parejas en la franja y conserva ambos libros. Su alcance es finito. No aporta una ocupación asintótica de las ramas tardías de Tao. [Contraste físico y aditivos](../../FRANJA_SEIS/COALESCENCIA/RELEVO_COLLATZ.md#primer-falsador-exacto-de-la-contracción)

## Parte pagada del término tardío

La cota de COALESCENCIA

$$
\sup_u\lambda_{\ell,t}(u)
  \le C\,X^{-67/80}\varphi^t/Z_1(X),\qquad \varphi^{10}<2^7
$$

vale también a \(J'\). En efecto, \(\varphi^{J'}\le X^{133/160}\), y \(67/80-133/160=1/160\). Todo par de la franja que se unió en \(J<t\le J'\) coincide y sigue vivo en \(J'\). Su masa conjunta está acotada por

$$
\sum_{\ell:m_\ell>0}
\frac{\sum_u\lambda_{\ell,J'}(u)^2}{m_\ell}
\le \sum_\ell\sup_u\lambda_{\ell,J'}(u)
=O(X^{-1/160}).
$$

Aquí \(q_\ell\ge J'\) para \(X\) grande y se conservan las bandas evaluables y el denominador previo. Esta cota usa preimágenes físicas y las palabras retenidas. El conteo de Banthia intervino en el contraste de la inferencia. [Cota de ocupación y árbol inverso](../../FRANJA_SEIS/COALESCENCIA/RELEVO_COLLATZ.md#cotas-para-coincidencias-iniciales-y-encuentros-tempranos)

## Siguiente desigualdad necesaria

Para \(t>J'\), en cada estado admitido con \(\chi_{\ell,t}(u)=1\) y \(u\bmod9\in\{2,8\}\), ponemos

$$
e=\lambda_{\ell,t-1}(2u),\qquad
o=\lambda_{\ell,t-1}((2u-1)/3),\qquad
s=e+o,\qquad d=\min(e,o).
$$

Se cumple \(sd\le 2eo\le2sd\). Fijado \(p>0\), definimos \(\varepsilon_X=(\log X)^{-1-2p}\) y

$$
B_p(X,Y)=
\sum_{\substack{\ell:m_\ell>0,\ J'<t\le q_\ell,\ \chi_{\ell,t}(u)=1\\
                  u\ge8,\ u\bmod9\in\{2,8\},\
                  d>\varepsilon_X m_\ell}}
\frac{s\,d}{m_\ell}.
$$

En cada \((\ell,t)\), \(\sum_u s\le m_\ell\) porque cada original vivo tiene un único estado siguiente. Los sumandos con \(d\le\varepsilon_X m_\ell\) pesan en conjunto a lo sumo \(2\varepsilon_X\sum_\ell q_\ell m_\ell\le16\lceil\log_2 X\rceil\varepsilon_X\). Con el tramo adicional ya pagado se obtiene

$$
\boxed{\displaystyle
B_p(X,Y)\ \le\ C_{>J}^{D}(X,Y)\
\le\ 2B_p(X,Y)+16\lceil\log_2 X\rceil\varepsilon_X+O(X^{-1/160}).
}
$$

Así, para cada \(p>0\) fijo, la desigualdad estrictamente necesaria, y también suficiente para la tasa pedida, es \(B_p(X,Y)=O((\log X)^{-2p})\), con la misma uniformidad en \(Y\) que se exija a \(C_{>J}^{D}\). Sólo quedan encuentros posteriores a \(J'\) en los que ambas ramas son apreciables respecto de su banda. Los cargos \(\Theta_{\rm entrada}+\Theta_{\rm sufijo}\) se conservan en la cota final de la franja. Con \(B_p\) a esa tasa y los timeouts \(O((\log X)^{-p})\), la masa de la franja es sumable sobre \(X_{i+1}=X_i^\alpha\). [Primer encuentro y criterio de sumabilidad](../../FRANJA_SEIS/COALESCENCIA/RELEVO_COLLATZ.md#primera-obligación-pendiente)

## Recibo de alcance

- **De Bono.** Se contrastó transferir un conteo localizado de originales rápidos o acotar la ocupación conjunta dentro de la franja. La desigualdad de relojes bloquea la primera transferencia. La segunda queda reducida a \(B_p\).
- **Papel y Lean.** Se reutilizan la firma compilada y el recibo de LocalFifths, y el contraste físico previo con sus libros. El contraejemplo de masas y la reducción de \(C_{>J}^{D}\) son en papel. Sigue abierta la cota de \(B_p\).
- Fuentes fijadas por SHA-256. RESULTADO BANTHIA a95b3ddb502e87a0d41e5dc4fcb3e05c1305644755b23434f9edeacc100982f2. LocalFifths 8a26639cff127a94bb7300b44c7ab0404a9560686f6b9516b427ded732f71c71. COALESCENCIA 8f6c5510dcc1f79de25a3ff395ee032e5731d96a2f92356a374fa0a33a030964.
