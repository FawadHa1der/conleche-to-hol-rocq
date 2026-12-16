# Preserve the request and declaration rows in the same run

The [revised selection](delta.json) includes the [corrected request](../agua-elf-print-request-v2/README.md)
and the complete [installation branch](../agua-elf-install-branch-v1/README.md).
In [caller_rows](../../../../rocq/AguaLELFOutputRows.v) the proof now
supplies the input and its length bound explicitly to avoid dependence
on the order in which Rocq infers those arguments. The request import
and this proof are the only changes from [v1](../agua-elf-request-rows-v1/README.md).
The four roots select 5,259 modules and 66,714 direct imports.

From the repository root, reconstruct both files in a fresh directory.

```sh
cd verification/cloud
python3 -B rocq_plan_delta.py unpack evidence/agua-elf-request-rows-v1/plan.json evidence/agua-elf-request-rows-v2/inputs evidence/agua-elf-request-rows-v2/delta.json
```

No proof run is claimed. The [v1 scope and open correspondence
obligations](../agua-elf-request-rows-v1/README.md) still apply.
`full_port_complete=false`.
