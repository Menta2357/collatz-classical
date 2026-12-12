# RELEVO COLLATZ · Encuentro de los antecedentes

## Eslabón comprobado

Para todo \(r\in\mathbb N\), en \(p=95+2^{24}r\) y \(t=32768p\) se cumple
\[
C(X(u))\iff C(X(w)).
\]
Aquí \(u=215039+10616832t\), \(w=11494+18596183472p\) y \(X(x)=3x+2\). Se preserva el original \(Y(t)=27u+20\). Se usa el consumidor compilado de Base0 con estos mismos índices. [Consumidor de Base0](../../../lean/DescensoPosterior.lean)

## Contraste físico en \(p=0\)

Las órbitas abreviadas de \(X(u(0))=645119\) y \(X(w(0))=34484\) se encuentran en 971. Cada libro \((j,s,B)\) conserva el extremo \(F^j(x)=z\) y la identidad \(2^jz=3^s x+B\). El reloj ordinario marca \(j+s\) pasos, pues cada impar abreviado representa una multiplicación \(3x+1\) y una división por dos.

| Origen | Extremo | Libro \((j,s,B)\) | Reloj ordinario |
|---|---:|---|---:|
| \(X(u(0))=645119\) | 971 | \((49,25,22424336835235)\) | 74 |
| \(X(w(0))=34484\) | 971 | \((86,51,859503511433981419480801796)\) | 137 |

En \(p=2^{82}a\) se conservan ambas palabras y sus dos libros. Sus extremos son \(971+2^{65}3^{30}a\) y \(971+3^{71}a\). Para \(a>0\) son distintos, ya que las pendientes tienen valuaciones diádicas 65 y 0. El contraste da el eslabón en el caso literal \(p=0\) y descarta la extensión afín de ese encuentro a relojes fijos. Palabras físicas y verificación entera

## Encuentro afín posterior en \(p\equiv95\pmod{2^{24}}\)

La comprobación de De Bono desplazó la atención del valor del encuentro a las pendientes de ambos antecedentes. Estas empiezan en \(2^{32}\cdot3^5\) y \(2^4\cdot3^{20}\). Si las palabras tienen relojes \(i,j\) e impares \(a,b\), la coincidencia de pendientes exige \(i-j=28\) y \(a-b=15\). Una búsqueda acotada de palabras físicas usó ese filtro para hallar el caso \(p=95\).

| Origen de la progresión \(p=95+2^{24}r\) | Libro \((j,s,B)\) | Reloj ordinario |
|---|---|---:|
| \(X(u)=99149320673279+2^{56}3^5r\) | \((56,28,37314177501243185)\) | 84 |
| \(X(w)=5299912324004+2^{28}3^{20}r\) | \((28,13,139150292)\) | 41 |

En \(r=0\) ambos libros terminan en \(31477854089\). Sus incrementos iniciales son divisibles por \(2^{56}\) y \(2^{28}\) respectivamente, de modo que no alteran las paridades del prefijo en cada brazo. Después de aplicar sus propios libros, ambas pendientes son \(3^{33}\). Por tanto, el encuentro físico es
\[
F^{56}(X(u))=F^{28}(X(w))
  =M(r)=31477854089+5559060566555523r.
\]
Además \(0<M(r)<\min(X(u),X(w))\) y \(M(r)\equiv20\bmod27\) por comparación de los coeficientes. La invariancia de llegada a 1 al desplazar una órbita da la equivalencia de los antecedentes. En el sentido requerido, se lleva \(C(X(u))\) hasta \(M(r)\) por el reloj 56 y se recupera \(C(X(w))\) por el reloj 28. Propagación afín con los cuatro libros

## Guardas y alcance

- **Original \(u\).** Satisface \(\texttt{LowRank}\) con rango 0 y \(\texttt{Eligible65}\). La condición \(\texttt{Eligible0}\) falla por \(3\mid u+1\). La guarda de Base65 se aplica en todo \(t=32768p\) por el teorema padre de la clase \(t=2048q\) con \(q=16p\).
- **Destino \(w\).** Satisface \(\texttt{LowRank}\) con rango 3 y \(\texttt{Eligible0}\). Se tiene \(w+2=8(1437+2324522934p)\), \(w\equiv2\bmod4\) y \(w+1\equiv2\bmod3\). La fase módulo 4 excluye ambos constructores de \(\texttt{NeighborGuard}\), y \(w+1\) es impar.
- **Transferencia.** Bajo \(\texttt{LowResidual0}\), el padre aplica \(\operatorname{Transfer}(w)\) a \(C(X(w))\) y obtiene \(\operatorname{Transfer}(u)\). La hipótesis de entrada de la implicación sigue siendo \(C(X(u))\). La familia comprobada para este eslabón es \(p=95+2^{24}r\), además del caso literal \(p=0\). Queda el eslabón para los demás valores de \(p\). [Definiciones de VecinosResiduals](../../../lean/VecinosResiduals.lean)

## Evidencia Lean

La hoja comprueba las dos guardas, los libros abreviados de cada brazo, el bloqueo de la primera extensión afín, el encuentro etiquetado de la nueva progresión y el consumo de \(\texttt{LowResidual0}\) en el índice original. El cómputo independiente verifica las paridades y los cuatro relojes ordinarios. [EncuentroAntecedentes.lean](../../../lean/EncuentroAntecedentes.lean) · Registro Lean

Lean 4.21.0 compiló la hoja. La auditoría registra únicamente \(\texttt{propext}\) y \(\texttt{Quot.sound}\) para los teoremas del relevo. Coincidieron los 246 hashes de los padres antes y después. Control de los padres
