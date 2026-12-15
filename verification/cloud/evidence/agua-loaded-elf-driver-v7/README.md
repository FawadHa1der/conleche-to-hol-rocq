# Recursive check of the loaded checker

The source plan and pins are byte-identical to the [completed
compiler run](../agua-loaded-elf-driver-v6/README.md). The sole
target AguaLELFChecker has 1,333 project modules in its dependency
closure. The incremental runner must recheck the source, object and
compiler receipts before running coqchk with the reviewed agua-elf
profile. The profile allows 10,800 seconds and 8 GiB of sampled
process-group RSS with a 7 GiB reserve. A passing recursive check
still leaves the source correspondence open. `full_port_complete=false`.
