# Collatz · Cinco fusiones y certificados de diciembre

12 de diciembre de 2026 · [Cuadro de resultados](notes/CUADRO.md)

**Estado general OPEN.** La equivalencia de Base0 y Base65 conserva dos obligaciones universales. Los resultados incluyen reducciones, encuentros físicos, obstrucciones locales y reglas condicionales. La conjetura permanece abierta.

En los pasos abreviados usamos $F(n)=n/2$ si $n$ es par y $F(n)=(3n+1)/2$ si es impar. Una palabra de $k$ pasos y $o$ impares lleva el registro $2^k F^k(n)=3^o n+B$. Cada fuente auxiliar conserva su propio registro. Los módulos de retorno impar emplean otro reloj. Sea $C(n)$ la llegada a 1 y $P(i)$ la implicación $C(3i+2)\Rightarrow C(27i+20)$.

| Línea | Resultado y evidencia | Obligación que permanece |
|---|---|---|
| Base0 y Vecinos | [La equivalencia actual](lean/CollatzResidualBase0Reserve15Witness.lean) incorpora [la transferencia de reserva 15](lean/Base0Reserve15Witness.lean) en $t=1178193516+2^{190}j$. Usa cuatro auxiliares admitidos por Outside. [Alcance](notes/RESERVA15_ALCANCE.md) y [recibo](receipts/RECIBO_INTEGRACION.txt). | Demostrar las transferencias restantes en Remaining0 y Remaining65. La disjunción respecto al catálogo anterior se revisó en papel. [Primer límite de la rama vecina](notes/BASE0_VECINOS_RANK/RELEVO_R15_VECINA.md). |
| K2 y Base65 | [Reserva 25](lean/K2R25Clocks.lean). Para $s=8+2^{23}z$ se excluyen los 45 pares de relojes de 2/0 a 46/44 del enlace estudiado. | Falta una entrada que aporte $C(A)\Rightarrow C(X(e))$ bajo las hipótesis disponibles. |
| D2 y Cobertura | [Tabla de 3456 residuos](lean/CoberturaD2RestOneTable.lean). La prueba de la fila general ya incorpora el puente desde $2n+1$. | Conserva restOne y smaller. [El análisis de la fila 615](notes/D2_COBERTURA/ROW615_DOS_BRAZOS_W4/RESULTADO.md) necesita el antecedente. |
| Terras y Weaver | [Regla para 92 rachas](lean/Terras92EnvelopeClass.lean) bajo los insumos de TerrasUniform91, primer cruce y la desigualdad de la envolvente. Incluye 251/158 y se acompaña del [caso 249/157](lean/Terras92Clock249157.lean). | Probar admisión o tratar los relojes excepcionales. El primer cruce se supone existente. |
| Tao, Lau, Banthia y R21 | [Nota de encuentros tardíos](notes/TAO_LAU/BANTHIA/COALESCENCIA_TARDIA/HISTORIA_ALTA/RELEVO_COLLATZ.md). El argumento en papel controla una parte de la masa por original. | Acotar el producto restante cuando ambos recorridos ya pasaron por la región baja. |

Otros módulos incluyen [cuatro familias Q81](lean/Q81R5PartitionPair.lean), [descenso etiquetado en 170 pasos](lean/Q81R5Label170.lean), [701](lean/Fusion701.lean) y [937](lean/Even937.lean). Las notas documentan etapas históricas, con las hipótesis de cada ensayo. Algunas quedan subsumidas por resultados posteriores. Las cuentas de familias con dominios distintos se mantienen separadas.

## Reproducción

Ejecutar desde la raíz de esta entrega con Python 3.10 o posterior.

```sh
python3 verify.py
```

El control por defecto comprueba las huellas SHA-256, las dependencias de los módulos del proyecto y las referencias de fuentes en los recibos. Reproduce los ocho recorridos de reserva 15, los prefijos de K2, el corte de D2-615 y el testigo de Terras 251/158. Los 510 módulos incluyen padres compartidos y etapas históricas. Las 60 notas son documentos de investigación.

Para una comprobación independiente de Lean, desde la raíz del repositorio con Lean 4.21.0 y el mathlib fijado en lake-manifest.json, preparar las dependencias y lanzar las auditorías.

```sh
lake exe cache get
lake env python3 outputs/COLLATZ_FUSIONS_20261212/verify.py --lean
```

La opción `--lean` reconstruye los módulos requeridos por los ocho archivos de auditoría en una carpeta temporal y los reimporta por separado. La opción `--all` incluye también los módulos complementarios del archivo. Cada comprobación necesita la versión indicada. No se incluyen binarios.

Los [recibos de la transferencia](receipts/RECIBO_WITNESS.txt) y su [integración](receipts/RECIBO_INTEGRACION.txt) proceden de las ejecuciones locales de Lean 4.21.0. El [resumen de las demás comprobaciones](receipts/summary.json) contiene extractos verificables y huellas de los recibos originales. Se omiten rutas privadas y registros operativos. Las huellas de los objetos binarios identifican las ejecuciones originales incluso si otra plataforma genera objetos diferentes.

## Alcance de la auditoría

Se verificaron los hashes, las dependencias locales y las cuatro reproducciones aritméticas en esta publicación. Se reutilizaron los recibos Lean disponibles sin una nueva reconstrucción del conjunto. El control de axiomas en los teoremas principales se puede repetir con los archivos de auditoría. El resultado más general de la integración mantiene literalmente el residual de Base65. El [teorema](lean/CollatzResidualBase0Reserve15Witness.lean) prueba una equivalencia. La reducción adicional del dominio es local y no se reivindica prioridad bibliográfica.
