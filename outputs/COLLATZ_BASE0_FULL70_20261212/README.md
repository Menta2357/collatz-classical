# Base0 · Exclusión de la fase admisible 6 módulo 32

La [equivalencia de Full70](CollatzResidualBase0Full70.lean#L342) restringe
la obligación de transferencia a los índices que quedan después de retirar
la fase 6 módulo 32 y conservar los filtros de [Six84](../COLLATZ_BASE0_SIX84_20261212/CollatzResidualBase0Six84.lean#L48).

```lean
theorem convergence_iff_exterior :
    (∀ n : Nat, 0 < n → Converges n) ↔
      (∀ i, LowRank i → Eligible0 i → ¬Removed i → i%32≠15 →
        ¬Base0Direct27.Direct i → ¬Nexo i → ¬Monks i →
        ¬(∃ j, i=6+96*j) → i%128≠84 → i%32≠6 → Transfer i)
```

**La premisa de la derecha sigue abierta.** Para el mapa abreviado $F$,
E divide un par por 2 y O transforma un impar $x$ en $(3x+1)/2$.
$C(x)$ significa que alguna iterada alcanza 1.
Con $X(i)=3i+2$ e $Y(i)=27i+20$, la transferencia $P(i)$ es
$C(X(i))\Rightarrow C(Y(i))$. La exclusión elimina obligaciones de
transferencia del enunciado equivalente. No da una densidad de convergencia.

## Cadena para todo $a=70+96j$

[transferFamily](CollatzResidualBase0Full70.lean#L277) asume únicamente el
nuevo Remaining0 y toma $j$ natural arbitrario. Estos son los siete encuentros
con sus relojes físicos independientes. Los índices auxiliares están
[definidos en la hoja](CollatzResidualBase0Full70.lean#L13).

| Brazo de origen | Brazo de llegada | Pasos en cada brazo | Terminal común |
|---|---|---|---|
| X(a) | X(u1) | 5 / 10 | 20 + 27j |
| Y(u1) | X(u2) | 10 / 11 | 14579 + 19683j |
| Y(u2) | X(u3) | 11 / 13 | 1619 + 2187j |
| Y(u3) | X(u4) | 13 / 9 | 43621 + 59049j |
| Y(u4) | X(u5) | 9 / 12 | 43622 + 59049j |
| Y(u5) | X(u6) | 12 / 6 | 539 + 729j |
| Y(u6) | Y(a) | 6 / 5 | 1613 + 2187j |

Cada encuentro transporta convergencia entre los dos brazos. Entre filas
consecutivas se usa $P(u_i)$ en sentido directo. Las seis transferencias
proceden del [exterior o del caso directo](CollatzResidualBase0Full70.lean#L193).
La admisión se prueba por separado para cada auxiliar. Ninguno está en
la fase 6 módulo 32. No hace falta suponer que converjan todos los
números menores, ni usar la equivalencia final para financiar la cadena.

[phase6_split](CollatzResidualBase0Full70.lean#L311) distingue los dos
restos admisibles, 6 y 70 módulo 96. El resto 38 falla porque 3 divide
$i+1$. Six84 ya había retirado el resto 6. La cadena recupera el resto 70
y [restaura Six84](CollatzResidualBase0Full70.lean#L320). En sentido
contrario sólo se restringe la premisa.

## Etapa intermedia incluida

[Base0SeventyThree](Base0SeventyThree.lean#L452) y
[Three70](CollatzResidualBase0Three70.lean) formalizan las
[tres subfamilias estudiadas antes en papel](../COLLATZ_BASE0_70_PAPER_20261212/README.md).
Para $j=633+1024t$ hay encuentro directo. Para $j=7+128t$ y $j=64t$
se usa la hipótesis recortada Outside70. Se incluye el cambio de fuente
para $t=1871+2048s$ en la última familia y el tratamiento de la fase 15
mediante dos auxiliares exteriores. Las tres progresiones quedan incluidas
en la prueba de Full70 y se cuentan una sola vez.

## Evidencia reproducible

Lean 4.21.0 compiló las tres hojas y cada auditoría se ejecutó por
importación independiente. Los [recibos portátiles](receipts.json)
conservan huellas de los originales y de los objetos compilados.
Los registros de [las tres familias](AuditBase0SeventyThree.txt),
[la integración intermedia](AuditCollatzResidualBase0Three70.txt) y
[Full70](AuditCollatzResidualBase0Full70.txt) contienen 39 consultas
de axiomas, incluidas dos repetidas. Sólo aparecen axiomas estándar.
El recibo final registra 328 archivos de dependencias intactos, correspondientes
a 164 fuentes y sus objetos. Se publican las fuentes y las huellas.

Desde esta carpeta del repositorio completo, ejecute `python3 -IB verify.py`.
El verificador coteja manifiestos, recibos, auditorías y las 164 fuentes
de [dependencias](parents.sha256). El [control afín](affine.py) lee las
palabras de los enunciados, comprueba la paridad en cada paso y los dos
coeficientes de $2^k F^k(x)=3^o x+B$ en 34 trayectos. Los 20 trayectos de la
etapa intermedia y los 14 de la cadena completa son controles separados.
La admisión lógica se justifica en Lean.

Para reconstruir las pruebas desde las fuentes con Lean 4.21.0 se puede
ejecutar `python3 -IB verify.py --lean` en la misma carpeta. El control
ordinario de integridad no recompila dependencias.
