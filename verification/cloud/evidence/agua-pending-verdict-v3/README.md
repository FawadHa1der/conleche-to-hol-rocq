# Integrated verdict and pending queue audit

The [seven targets](plan.json) have 1,999 modules and 23,943 imports.
The [previous plan](../agua-pending-verdict-v2/README.md) differs only
in the digest of AguaLNoVerdict. The [395-module kernel result](../agua-source-aborts-v2/README.md)
already checks that proof. The [1,040-module selection](../agua-source-pending-v2/README.md)
isolates source errors and queue promotion from the loaded image.

Use the [integrated profile](../../AGUA_ELF_AUDIT.md) after diagnostics.
The driver requires the exact targets, an import path from AguaLELFVerdict
to AguaLELFChecker and a digest over the sources and imports of all 1,333
modules from the [interrupted audit](../agua-loaded-elf-driver-v7/README.md).
A single recursive kernel pass can then cover the union. An incomplete
pass has no audit credit. This is a proposed check. The full source
correspondence is still open. `full_port_complete=false`.
