# Integraciones desde 1107 NET56 hasta DOWN273

Lote incremental sobre `18196628b349ae758adcdb585b9fa53b97dd5755`. Las diez integraciones conservan la equivalencia entre la convergencia universal de Collatz y su respectivo `Remaining0`. Cada etapa retira obligaciones de transferencia admitidas por el residual anterior.

| Etapa | Recibo | Exclusión dentro del residual anterior |
|---|---|---|
| 1107 Nine | 9d63e90c | `NineCRT.Cut` bajo `Salida545875.Pending` |
| 1107 Outer Full | 61f38bce | `FrontierOuterFull.Cut` |
| Host24 | 081c4a2a | `Host24.Cut` |
| Host All | 9d2d4627 | `HostAll.Cut` |
| Host Multi | 054081d9 | `HostMulti.Removed` |
| J61 | 53433cd9 | El corte de `Host61Compose` |
| Ports45 | d7936bc3 | `Ports45.PortCut` |
| NET15 | 10aed0ae | `Net15.PortCut` |
| NET11 | aa427bfe | `Net11.PortCut` |
| DOWN273 | d8a3d776 | `Down273.JCut ∨ Down273.ACut` |

La última integración retira las progresiones `A(t)=105+143327232*t` y `J(t)=342289+463856467968*t` dentro de `LiveNow`, descontado lo retirado por NET11. Las transferencias de las fuentes B y C se recuperan del exterior y satisfacen `NewDown` desde J. El puente de A usa la transferencia ya recuperada de J. Las 523 dependencias y las ponderaciones de `weights522` permanecen fijadas. La premisa universal sobre el residual sigue abierta. [Equivalencia y delta exacto](lean/CollatzResidualBase0Rank0P53Down273.lean) · [Puentes y guardas](lean/Down273.lean)

## Recuperación de Exact68

La fuente histórica `CheckExactFallback.lean` se conserva en `audit/`. El módulo `Entrada545875ExactWidened.lean` es una copia literal con el nombre requerido por el import. Los dos archivos tienen SHA-256 `2edd5e608fc96f894c7c335a6170aa5d7a18e018bc0c1ca95145aa68b8b8d373`. La recuperación registró las huellas tanto del objeto histórico como del objeto con el nombre del módulo, y verificó que el consumidor `Union1107Wide68` produce el mismo objeto en ambas comprobaciones. Se preserva la reimportación independiente del consumidor. [Fuente con el nombre del módulo](lean/Entrada545875ExactWidened.lean) · [Auditoría del consumidor](audit/CheckUnion1107Wide68.lean)

## Reproducción

Ejecutar desde el checkout con Python 3.10 o posterior.

    python3 -IB outputs/COLLATZ_P53_DOWN273_20261221/verify.py

El verificador comprueba las huellas, la clausura transitiva de 827 fuentes, diez reimportaciones de integraciones, seis registros complementarios, la guarda finita de Exact68 y 57 encuentros afines de NET15, NET11 y DOWN273. También comprueba los precios estrictos de las llamadas indicadas, la separación de sus progresiones y las huellas locales de cinco dependencias auxiliares con reimportación registrada. Las actas adjuntas recogen las declaraciones y los axiomas en forma estructurada. [Dependencias](dependencies.json) · [Recibos](receipts.json) · [Manifiesto](SHA256SUMS)

Para reproducir la comprobación en Lean 4.21.0, el mismo verificador admite `--rebuild-with-lean /path/to/lean`. Esa opción compila la clausura en una carpeta temporal y ejecuta las hojas de reimportación por separado.
