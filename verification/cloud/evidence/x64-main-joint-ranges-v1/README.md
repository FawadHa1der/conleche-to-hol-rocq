# One file for the x64 input loop and checker request

The [plan](delta.json) against the [request base](../agua-elf-request-rows-v1/plan.json)
includes the [buffered startup drafts](../x64-main-joint-v1/README.md).
Of 1,721 modules and 22,746 imports, the [forecast](forecast.json)
found 1,710 matching receipts. There are eleven new modules,
ten shared by the two targets. Use the worker and linked queue
origins in that order. The first target alone selects 520 modules.

* `X64MainJointRanges.concrete_demo` supplies the 23 distinct file
  slices needed for the buffered witness. The read site is shared.
  The file alone is a sparse example without the ELF header.
* `X64MainJointRequest.combined_demo` merges 18 additional slices
  into the existing 345-piece request image. Four caller ranges
  are already present, and the return byte comes from the output code.
  The file has the same pin data as its background function.
* `AguaLELFJointImage.joint_demo` specializes to the linked checker
  text. The sequential request theorem uses the same file layout,
  with a different start state. A machine-state transfer between
  the two remains open.

The [inspection](inspection.json) checked the 453 demo bytes and
10,885 distinct combined bytes against the pinned ELF. It did not
recheck the separate 1,132,694-byte generated checker text.
The [79 tests](tests.log) include mutations at all 453 positions
and overlap checks. Run from the checkout root with the archived ELF.

```sh
export X64_UPSTREAM=/workspace/upstream-con-agua
export X64_RANGES_SOURCE="$PWD/rocq"
export X64_CHECKER_ELF=/workspace/.proof-native/recovery/archived-checker-v2.elf
cd verification/cloud
python3 -B inspect_x64_main_joint_ranges.py --elf "$X64_CHECKER_ELF" --upstream "$X64_UPSTREAM"
python3 -B -m unittest -v test_inspect_x64_main*.py
```

These static checks do not certify the proof drafts, actual services or
complete execution. `full_port_complete=false`.
