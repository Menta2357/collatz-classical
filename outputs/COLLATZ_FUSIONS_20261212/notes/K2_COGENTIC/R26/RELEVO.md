# Cogentic y K2 en reserva exacta 26

La progresión histórica es `t(j)=205275297879832349+2^58*j`, para todo natural `j`. El índice original es `a(j)=Base65K2.originalIndex(t(j))`. Lean certifica su forma afín, su rango uno y `Eligible65`.

La fuente de transferencia es `c(j)=95541186233057056511753994+134150929655722049475182592*j`. Su rango es dos, satisface `Eligible0`, es estrictamente menor que `a(j)` y cumple `c(j)≡18 mod24`. Las identidades históricas son `t=29+256h`, `h=55+512p` y `c=6566745598674+61004779879896p`.

| Recorrido físico | Pasos abreviados | Impares | Aditivo |
|---|---:|---:|---:|
| X(a) al terminal común | 76 | 41 | 47565413054499011653634 |
| X(c) al terminal común | 44 | 21 | 11060620673696 |
| Y(a) a Y(c) | 32 | 20 | 53591751044 |

El terminal común es `170427009623729967227828+239299329230617529590083*j`. Los tres libros preservan cada origen y su propio reloj. La diferencia entre los libros de los dos antecedentes es `(32,20)`, igual al libro histórico entre las etiquetas.

`antecedents_iff` transporta la llegada a uno entre X(a) y X(c). Bajo la transferencia local del índice menor c, se obtiene la convergencia de Y(c). El libro histórico recupera la convergencia de Y(a). El consumidor `transfer_local` pide únicamente las transferencias `Transfer i` de índices estrictamente menores que a dentro de `LowRank` y `Eligible0`. `transfer_of_covered` consume `LowResidual0` para satisfacer ese contrato.

`reserve26` certifica la identidad numérica `131665394+1162261467h+1=2^26*q` con `q` impar. El cofactor es `13887391475301465+19499511680335872*j`. La prueba de transferencia utiliza directamente los tres libros físicos anteriores.

Lean 4.21.0 compiló la hoja con un solo hilo, sin reparar el intento inicial. Una importación separada comprobó las once firmas públicas y auditó sus axiomas transitivos. Los 829 archivos padres conservaron sus huellas. Las identidades de los tres representantes se cotejaron previamente mediante aritmética entera. La integración con los residuos restantes corresponde al módulo consumidor del coordinador.

El resultado es una transferencia para esta progresión bajo `LowResidual0`. Las otras reservas y los residuos globales permanecen pendientes. El archivo Lean queda estable tras su compilación.

[Hoja Lean](../../../lean/K2CogenticR26.lean) · Auditoría · Recibo
