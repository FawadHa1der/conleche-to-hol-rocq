# Return diagnostics duplicate recovery

The historical estimate covers the five superseded failures
`x64-rom-check-return-v1` through `v5`. Keep both complete compiler
origins and their receipts, the [paired v8 build](../x64-rom-pair-report-v8/README.md)
and the [return v6 build](../x64-rom-check-return-v6/README.md).
This operation grants no proof credit. The return theorem still assumes
the reader inputs, setup and reserved-return trace. Kernel and end-to-end
verification remain separate.

## Read-only estimate

| Failed return build | Selected copies | Logical bytes | Allocated bytes |
| --- | ---: | ---: | ---: |
| v1 | 1,531 | 121,798,835 | 124,899,328 |
| v2 | 1,499 | 125,260,106 | 128,286,720 |
| v3 | 1,522 | 126,346,152 | 129,421,312 |
| v4 | 1,599 | 130,161,714 | 133,394,432 |
| v5 | 1,635 | 132,370,851 | 135,671,808 |
| Total | 7,786 | 635,937,658 | 651,673,600 |

The allocation estimate uses 512 bytes per block reported by stat.
Actual free space can differ. The preview inspected the working files
read-only before publication. It created no recovery plan on disk.
Its predicted plan is 975,258 bytes with SHA-256
`6ccb0525f0a9499566541ecb2dea27d9a1ae22aa7b1cc9db29cabf5db5aea22c`.
No locked plan was published and no objects were retired.

## Direct consumers outside this series

The [archive check](../../rocq_focus_inputs.py) matches the complete input
maps of both coqdep and coqc to the earlier successful object records.
The [report](focus-inputs.json) covers 1,763, 1,768 and 1,779 objects in
return v2, v3 and v4 plus 1,797 in agreement v1. Keep all 7,107 working
objects. The original estimate examined only the seven builds in this
series and missed these separate checks. The tool now rejects applying
the full retirement or any individually protected selection. Any smaller
proposal needs separate review of its consumers.

Run these read-only checks from the repository root.

```sh
python3 -B verification/cloud/rocq_focus_inputs.py
python3 -B verification/cloud/test_rocq_focus_inputs.py -v
python3 -B verification/cloud/test_rocq_return_copies.py -v
```

The original [manifest](manifest.json) remains available as evidence
of the estimate. The historical return recovery tool retains its dry
run and restore paths. It has no published live recovery plan.

`proof_acceptance=false`, `full_port_complete=false`.
