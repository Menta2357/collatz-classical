# RELEVO COLLATZ · fase 147 de DoubleShadow46

**Primer bloqueo exacto.** Toda la fase \(r=5,\ g\equiv147\pmod{256}\) es físicamente realizable y está contenida en D12. Su índice original es `K2D12LowResidual.u (6+16*s)` para cada \(s\in\mathbb N\). La segunda exclusión de `Base65FiveResidual.Remaining65` elimina la clase entera. [Definición de las cinco exclusiones](../../../lean/Base65FiveResidual.lean)

## Contraste exacto

Escribimos \(x(a)+1=32q\), con \(q\) impar, y \(g=27q\). El inverso \(27^{-1}\equiv19\pmod{256}\) da \(q\equiv233\pmod{256}\). Por tanto, \(x(a)+1\equiv7456\pmod{8192}\). La congruencia del corte es \(5591+4787a\equiv7456\pmod{8192}\), con \(4787^{-1}\equiv3195\pmod{8192}\). Así se obtiene la clase completa
\[
a=3091+8192s,\qquad q=1010552865769+2677850419968s,\qquad s\in\mathbb N.
\]
El original conserva \(t=29+64a=197853+524288s\) y \(Y(\operatorname{originalIndex}(t))=y(a)\). Además,
\[
t=1245+32768(6+16s),\qquad
U=\operatorname{originalIndex}(t)=113430891705464+300578991243264s.
\]
Como \(U\equiv308\pmod{324}\), tiene rango uno y cumple `Eligible65`. La exclusión procede de la identidad de índice \(U=\texttt{K2D12LowResidual.u}(6+16s)\).

| Exclusión de `Base65FiveResidual` | Módulo en el índice | Residuo de \(U\) | Residuo excluido | Resultado |
|---|---:|---:|---:|---|
| K2Transfer16 | 37572373905408 | 713769989240 | 9173316728 | Disjunta |
| D12 | 18786186952704 | 713769989240 | 713769989240 | Incluida, con testigo \(6+16s\) |
| Fuente larga | 2348273369088 | 713769989240 | 1887906673784 | Disjunta |
| Fase 185 integrada | 300578991243264 | 113430891705464 | 82903337907320 | Disjunta |
| D2 fila 151 | 165888 | 42104 | 30764 | Disjunta |

## Realización histórica

Desde los dos cortes históricos se conservan \(O^5\) desde \(x\) y \(E^5\) desde \(27x-5=32(27q-1)\). Estos tramos llegan a \(9g-1\) y \(g-1\). Si \(g=147+256j\), los dos pasos `EO` llevan a \(9Z+2\) y \(Z\), con \(Z=110+192j\equiv46\pmod{64}\). La fila 46 lleva ambos a
\[
F=47+81j=8633121552488+22876792454961s.
\]

| Recorrido físico | Palabra | Libro \((n,o,c)\) | Incremento de entrada dividido por \(2^n\) |
|---|---|---:|---:|
| \(m(a)\to F\) | `EEEEEEOEOOOOOEOEEEEEO` | \((21,8,1723840)\) | \(3486784401s\) |
| \(Y(U)\to F\) | `EEOOOOEOEOOOEOOEEOEOEOOEEEEEEEOEOOOEE` | \((37,18,114404427364)\) | \(59049s\) |

Las paridades y los aditivos se comprobaron en el representante \(s=0\) mediante el recorrido directo y la inversión de la palabra. En cada fila, sumar \(2^n k\) a la entrada preserva las paridades y el aditivo y suma \(3^o k\) al terminal. Esto extiende los dos libros a todo \(s\). [Interfaz de Nexo](../../../lean/K2DoubleShadow46.lean)

## Lean y próxima obligación

`exactParameter` certifica la clase completa. `noResidualWitness` produce un índice D12 a partir de cualquier testigo físico, `disjointFromOtherFour` comprueba las otras exclusiones y `pathM` y `pathY` certifican ambos recorridos. Lean 4.21.0 compiló la hoja y una importación independiente confirmó las firmas y los axiomas. Los 727 archivos del manifiesto de dependencias coincidieron antes y después. [Módulo Lean](../../../lean/K2DoubleShadow46R5Phase147.lean) · Auditoría · Recibo

El contraste de De Bono fue resolver la guarda en el parámetro histórico y comparar su imagen con el residual antes de buscar un puente. La inclusión exacta en D12 cierra esta ruta como candidata a una nueva exclusión. La próxima obligación es fijar una guarda física distinta cuya imagen sobreviva a las cinco exclusiones. La prueba del residual de `LowResidual65` sigue abierta.

**Límites del resultado.** `NO_DENSITY_THEOREM`, `NO_RHO_CERTIFICATE`, `NO_ALMOST_ALL`, `NO_GLOBAL_COLLATZ_CLAIM`.
