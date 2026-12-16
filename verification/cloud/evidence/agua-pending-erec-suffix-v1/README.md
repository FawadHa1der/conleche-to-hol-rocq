# From the promoted group to a pending check

[The suffix](../../../../rocq/AguaLPendingSuffix.v) retains the concrete
install call and the ordered steps still to execute after it. Given an
ABI handoff, it exposes the prepared declaration tag, installed group,
returned words, promotion and enqueue. Two obligations suffice for a
decoded pending item and its observed phase B call.

* The actual promoted name, type, parameter and value words must fit
  32-bit handles.
* The group at this particular pending pointer must remain decodable
  through the remaining declarations. The empty suffix discharges
  this condition immediately.

[Compaction](../../../../rocq/AguaLPendingCompact.v) preserves EREC
and the queue independently. [Both promotion paths](../../../../rocq/AguaLPendingArms.v)
extend the active EREC prefix after dispatch. [The branch proof](../../../../rocq/AguaLPendingCuts.v)
separates the deferred install from an immediate check. The dispatch
module exports its existing read-only pin and guard facts for reuse.

[The loss lemma](../../../../rocq/AguaLPendingLoss.v) reduces failed
preservation in a successful declaration to a witness involving an
`and_pin_ok` or immediate `check_decl` call. Excluding such witnesses
is sufficient. The general exclusion and handle bounds are open.

[The source scan](writers.json) traversed all 1,819 function definitions.
The 62 compaction functions only target array 240. The complete
installation call graph contains 39 possible writers of array 136.
The guard reaches 11 of them and the immediate checker reaches 25.
Syntactic reachability alone cannot show whether an old slot survives.
[Nine tests](tests.log) passed, including changes to the call graph,
write targets, and Rocq safety claims. Reproduce from the root with
the pinned Linux source chunks available.

```sh
cd verification/cloud
python3 -B inspect_pending_suffix.py
python3 -B -m unittest -v test_inspect_install_data test_inspect_pending_suffix
```

The [plan](delta.json) unpacks against the
[request plan](../agua-elf-print-request-v1/plan.json) to 2,101 modules
and 25,647 imports. Its five new modules contain 31 draft proofs.
Compilation and recursive checks are pending. `full_port_complete=false`.
