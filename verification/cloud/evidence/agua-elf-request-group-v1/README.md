# Grouping the ELF request assumptions

The [selection](delta.json) adds [one reporting module](../../../../rocq/AguaLELFRequestAssumptions.v)
to the [image selection](../agua-elf-request-image-v1/README.md).
There are eight targets, 2,055 modules and 24,954 imports. Use this
selection for a first compile and reuse the 2,013 verdict objects.

The earlier [verdict query](../agua-pending-verdict-v9/README.md)
took 43.236 seconds. The request had eleven queries in files with
1,321 or more dependencies including the decoder. A single query
lets the prover traverse common dependencies once. This gives a
combined report. Individual theorem diagnostics can be obtained by
splitting the query if it lists any assumptions.

Run `python3 -B compare.py` here with the current sources and the
earlier Git revision available. The [comparison](compare.log)
verified the original proof text, ordered list of 21 theorem names,
direct imports and all 2,013 earlier module entries. The new
[image](image.json) and [return](frame.json) inspections used the
same commands as the previous two plans. [35 tests](static-tests.log)
passed. Reconstruct the provisional compiler inputs from here with

```sh
python3 -B ../../rocq_plan_delta.py unpack ../agua-elf-print-request-v1/plan.json inputs delta.json
```

Compilation and independent kernel checking remain pending.
`full_port_complete=false`.
