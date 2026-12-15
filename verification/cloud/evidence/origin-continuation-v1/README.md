# Recovering later Linux compiler results

On a fresh machine, the [recovery helper](../../restore_rocq_origins.py)
can include the later archived compiles in the initial recovery. Use the
complete checkout at `/workspace/conleche-to-hol-rocq`. These two commands
were tested here with temporary destinations.

```sh
cd verification/cloud
python3 -B restore_rocq_origins.py main --continuation
python3 -B restore_rocq_origins.py agua --continuation
```

* [Main](main.log) checked 28,350 files including the original commands
  behind all 1,744 modules of the first reachable shutdown path.
* [Agua](agua.log) checked 23,756 files, including the first 1,200 of
  1,333 modules of the [integrated driver](../agua-loaded-elf-driver-v4/README.md).
  Later runs read all contiguous archived batches. The build's pinned
  coqdep report, command receipt and output establish their order.
* All [22 fixture tests](tests.log) passed. Run
  `python3 -B -m unittest -v test_restore_rocq_origins` in the same directory.

For an actual restore, add `--restore` to each command on a machine
where the original output directories are absent. The helper refuses
to replace existing directories. The [base recovery](../linux-cold-rebuild-v1/README.md)
without `--continuation` remains available for the earlier origins alone.
For each group run the printed `rocq_incremental.py --check-origins`
command with Python after restoring the pinned switch. Partial origins
may have missing markers for unfinished modules. Use only the listed
origins, with the matching source files and dependency objects. The
incremental runner checks the original Linux compiler command and tool
hashes again before reuse.

These are private reconstruction tests. They left the live directories
alone and ran no proof jobs. All acceptance and recursive kernel
requirements still apply. `full_port_complete=false`.
