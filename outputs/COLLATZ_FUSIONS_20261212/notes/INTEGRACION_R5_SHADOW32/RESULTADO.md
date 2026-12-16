# Carril K2 r=5 e integración de Shadow32

## Carril K2 bajo `LowResidual0`

`K2DoubleShadow46R5Uniform.transferOfEntry` obtiene `Transfer` en el índice original de cada entrada física $x(a)+1=32q$, con $q$ impar. `exactR5` identifica toda esa población con $a=19+64h$, y `original` conserva la identidad de $Y$ con $t=1245+4096h$. `transferOfParameter` da la transferencia para todo $t\equiv1245\pmod{4096}$. [Hoja K2](../../lean/K2DoubleShadow46R5Uniform.lean) · Auditoría K2

El caso $h=0$ usa la hoja D12 y $h=1$ la fase 245. Para $h\ge2$, los cuatro recorridos físicos del puente ya certificado valen con $j=h-2$. Sus libros $(4,1,2)$, $(10,5,878)$, $(6,3,92)$ y $(8,5,908)$ registran pasos abreviados, impares y aditivo, en ese orden. Se conservan las transferencias de los dos índices menores admisibles de Base0 y los libros de los dos casos de borde.

## Shadow32 bajo la inducción local original

`CollatzResidualShadow32.restore` usa `Base0Shadow32.transfer` para $t=23475224034621993373292+2^{76}j$, en el mismo índice $w(t)$. Los brazos del pivote se encuentran en 64 pasos abreviados cada uno. Sus libros son $(64,38,11076780691305307481)$ y $(64,36,10776591420711309239)$. La transferencia en el índice histórico consume `LocalIH` en un índice menor elegible. La guarda corresponde a esa progresión. [Integración Shadow32](../../lean/CollatzResidualShadow32.lean)

## Equivalencia conjunta

`CollatzResidualR5Shadow32.convergence_iff_remaining` expresa la convergencia universal como la conjunción del residual de Base0 con Shadow32 incorporado y el residual de Base65 con todo $r=5$ retirado. Reconstruye `LowResidual0` desde el primer residual para aplicar la prueba de K2. La definición de Base65 conserva las once exclusiones históricas, que se solapan parcialmente con el carril ahora cubierto. Ambos residuos siguen abiertos. [Equivalencia Lean](../../lean/CollatzResidualR5Shadow32.lean) · Recibo
