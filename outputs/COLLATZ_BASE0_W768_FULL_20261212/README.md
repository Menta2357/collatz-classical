# Base0 · Transferencia para toda la familia W768

Sea F el mapa que divide entre dos en los pares y toma (3x+1)/2 en los impares. Escribimos C(x) si la órbita de x alcanza 1. Para todo t natural, incluido cero, sea u = 508 + 768t.

[CollatzResidualBase0W768Complete.transfer](CollatzResidualBase0W768Complete.lean) demuestra **C(3u+2) → C(27u+20)** suponiendo únicamente el nuevo Remaining0. Esta hipótesis exige las transferencias de los índices elegibles de rango bajo que quedan fuera de las exclusiones anteriores y de toda W768. El lema `remaining_iff` reconstruye el [residual anterior](../COLLATZ_BASE0_T68_20261212) a partir del exterior. La igualdad lógica que resulta es

    (∀ n > 0, C(n)) ↔ Remaining0 ∧ CollatzResidualP2H0.Remaining65

Ambas obligaciones universales siguen abiertas. La segunda se conserva literalmente. Esta entrega comprende las clases parciales anteriores de W768.

## Cómo se cubren las excepciones

Los auxiliares se obtienen directamente del nuevo dominio exterior. Todos los índices excluidos de Base0 son 28 módulo 32. Se conservan las cinco rutas de [W768](../COLLATZ_BASE0_W768_20261212). El lema `transferJ` trata la excepción t ≡ 741 módulo 1024. El lema `transferC` distingue los órdenes ternarios de c+1 para c = 2778402 + 4194304t. Los órdenes de 0 a 6 tienen pruebas separadas y todos los órdenes de 7 en adelante comparten una ruta. Para el auxiliar largo v ≡ 101 módulo 128 se tiene (v+1) ≡ 6 módulo 32.

El caso mixto t = 1775333 satisface simultáneamente t ≡ 741 módulo 1024 y t ≡ 1676 módulo 2187, con orden ternario 8 para c+1. Los lemas `mixed_facts` y `mixed` certifican la aritmética y la transferencia condicionada en ese caso.

## Reproducción

Con Python 3.10 o posterior, ejecute `python3 -IB check.py` para comprobar los 31 recorridos afines, las paridades y las identidades de la forma 2^k F^k(x) = 3^o x + B. Lean verifica la admisión y las implicaciones lógicas.

Para comprobar también los manifiestos y localizar todas las dependencias, ejecute `python3 -IB verify.py`. Conserve los paquetes hermanos [T68](../COLLATZ_BASE0_T68_20261212), [reserva ternaria cuatro](../COLLATZ_BASE0_T56_20261212), [acceso directo a Base65](../COLLATZ_BASE0_T50_20261212), [transferencia cruzada](../COLLATZ_BASE0_T29_20261212), [seis clases módulo 81](../COLLATZ_BASE0_T14_20261212), [reserva ternaria exacta 2](../COLLATZ_BASE0_T11_20261212), [transferencia para t ≡ 8 módulo 9](../COLLATZ_BASE0_T8_20261212), [segundo enlace ternario](../COLLATZ_BASE0_T5_20261212), [primera salida ternaria](../COLLATZ_BASE0_TERNARY81_20261212), [W768](../COLLATZ_BASE0_W768_20261212), [WholeW](../COLLATZ_BASE0_WHOLE_W_20261212), [dominio](../COLLATZ_BASE0_DOMAIN620_20261212), [productor 620](../COLLATZ_BASE0_HISTORICAL620_20261212), [fases](../COLLATZ_BASE0_PHASE103_20261212) y [dependencias](../COLLATZ_FUSIONS_20261212). Añada `--lean` para reconstruir las importaciones en un directorio temporal con Lean 4.21.0 y ejecutar la [auditoría independiente](AuditW768Complete.lean).

El [recibo](RECIBO.txt) registra la compilación original con los padres reutilizados, la reimportación y los axiomas de 23 declaraciones. Los objetos binarios originales se identifican mediante sus huellas. Se distribuyen las fuentes.
