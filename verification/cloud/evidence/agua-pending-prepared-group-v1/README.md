# Preserve the declaration and parameter tables until enqueue

[The frame](../../../../rocq/AguaLInstallDataFrame.v) covers arrays
67 and 68. For successful calls on the selected list it preserves both
arrays, including the parameter vector used by the reconstructed group.
The proof obligations use the source program's array safety predicate.

[The dispatch proof](../../../../rocq/AguaLInstallRowReads.v) now
computes tag and name offsets with the declaration geometry alone.
The following counts compare with the
[earlier dispatch plan](../agua-install-row-reads-v1/plan.json).
The baseline is the [2,088-module selection](../agua-elf-main-argv-v1/README.md).

| Dispatch proof | Recursive modules | Direct imports | Outside baseline |
| --- | ---: | ---: | ---: |
| With the full name interpretation | 1,471 | 14,069 | 624 |
| With the two local address lemmas | 509 | 4,933 | 2 |

The declaration and name interpretation still matter for source
correspondence. This split allows checking dispatch independently.

[The installation proof](../../../../rocq/AguaLPendingInstalled.v)
now carries the prepared arrays past the guard, table count, cache
flush, scratch entry and reset. It reads the same tag and raw name and
reconstructs the group from the **prepared heap**. [The fold](../../../../rocq/AguaLPendingInstalledFold.v)
threads this frame through interning and all earlier iterations. The
successful install and promotion, slot and remaining installation
suffix retain their execution witnesses. This still requires handle
bounds for promoted decoding and EREC preservation through the suffix.

The [independent scan](writers.json) checked the hashed definitions of
1,819 functions. It found three direct DECL writers, 19 functions
including their callers, 19 direct DLP writers and 38 including their
callers. The seven selected calls reach none of them. [Five tests](tests.log)
include an unrecognized operation, a recursive call cycle and altered lists.
Reproduce from the root with the Linux generated sources restored.

```sh
cd verification/cloud
python3 -B inspect_install_data.py
python3 -B -m unittest -v test_inspect_install_data
```

The [plan](delta.json) unpacks against the
[request plan](../agua-elf-print-request-v1/plan.json) to 15 targets,
2,091 modules and 25,475 imports. It includes three additional modules
and revises the two installation drafts. All claims about proof scripts
remain provisional pending compilation and recursive audit.
`full_port_complete=false`.
