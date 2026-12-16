# Remaining checks on the recovered pending queue

[AguaLELFWorkerCheck](../../../../rocq/AguaLELFWorkerCheck.v) uses the same
prepared heap for PIN[53], the aligned records and the worker reduction.
The [two-target plan](delta.json) extends the [request base](../agua-elf-request-rows-v1/plan.json)
to 5,892 modules and 75,024 imports. Its predecessor is the
[visibility selection](../agua-visibility-v1/README.md). This revision
also keeps the parameter vector in array 68 and uses direct conversion
for the env_push lookup.

* The [zero handle check](inspect_zero.log) compares phase A and worker
  scripts and checks the generated definitions used in the pin derivation.
* The [axiom check](inspect_axiom.log) covers the pin comparisons, offsets
  and 640 branch and visibility cases. The [basis check](inspect_basis.log)
  reads all ten raw and annotated counts from the 21,375-byte ROM.
* The [level comparison scan](check_lq_sites.log) classifies 34 returns
  of nine functions. The same 533 functions are reachable from each of
  infer, whnf and defeq. Four call lvl_eq_c directly.

Reproduce from this directory with the generated checker sources in
`/workspace/.proof-native/linux-generated`.

```sh
for i in inspect_axiom inspect_basis inspect_zero check_lq_sites
do
  python3 -B "$i.py" /workspace/.proof-native/linux-generated
done
```

The drafts require inductive widths after successful source installation,
cold stamps at reset, heap extension, the core simulations and the four
Boolean theorem checks. The source mode, fuel and reserved pins still need
to be related to the loaded checker. These are static checks. Compilation
and recursive verification are pending. `full_port_complete=false`.
