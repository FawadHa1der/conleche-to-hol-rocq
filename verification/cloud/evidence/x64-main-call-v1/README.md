# Default main call to ca_start

The [static comparison](inspection.json) authenticates the archived
ELF, pin data and ConAgua main.c. It checks the default path, register
moves, the CALL at virtual offset 1,499,044, the target 1,675,062 and
the return site 1,499,049. File offsets and virtual addresses differ
at the CALL. The ELF pin buffer starts at offset 12,400 and matches all
1,441,908 original bytes. The comparison also checks the accept word,
status bit operations, region size, and all 160 reason messages using
their relative offsets. The [tests](inspection-tests.log) include
mutations of the pin data, CALL, caller and reason bytes.

To repeat on the original Linux inputs, run from the repository root.

```sh
export X64_CHECKER_ELF=/workspace/.proof-native/recovery/archived-checker-v2.elf
python3 -B verification/cloud/inspect_x64_main_call.py --elf "$X64_CHECKER_ELF" --source rocq/X64ELFMainCall.v
python3 -B verification/cloud/test_inspect_x64_main_call.py -v
```

The [focused plan](plan.json) retains 420 unchanged dependencies of
the [loaded checker](../agua-loaded-elf-driver-v6/README.md) and adds
three modules. X64ELFMainCall decodes the CALL. AguaLELFMainCall uses
the embedded pin bytes to construct the ABI buffer and checks the
return address store. AguaLELFMainImage joins those slices to the
earlier file model. The caller registers are still prepared just before
the CALL. The inspection gives no execution proof of the preceding
instructions, the later print routine or any external I/O.
`full_port_complete=false`.

## Diagnostic run

The [compiler review](diagnostics.json) and [origin check](check-origins.log)
cover 420 copies and the new X64ELFMainCall proof. The arithmetic tactic
in AguaLELFMainCall lacked the concrete stack position at line 115.
AguaLELFMainImage was blocked. The [build](build.tar.gz) and
[new object](new-compiler-outputs.tar.gz) have SHA-256 sidecars.
The [retry](../x64-main-call-v2/README.md) supplies all arguments to
the text preservation lemma.
