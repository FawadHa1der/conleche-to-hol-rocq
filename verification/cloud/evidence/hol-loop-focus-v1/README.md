# Row 127 core loop diagnostics

The [selector](diagnose_loop.py) checks original theorem statements
and direct dependencies with tightened tactics. It uses the [frozen
extension](hol_knot_extension.py.gz) and the preceding core selector.
The [failure in the full replay](../hol-rows-111-166-v2/README.md)
came before the first export. The first proof now splits on the
Boolean argument before reducing the conditional under the fuel
abstraction. Direct specialization supplies monotonicity.

[Trial A](loop-a.log) checked all three projection fuel theorems.
The [review](review-loop-a.json) verified both commands, 1,671 inputs
and 419 completed events in 22.983 seconds of runtime. The [archive](trial-loop-a.tar.gz)
includes the instrumented sources, exact candidate, logs and receipts.
Verify its SHA-256 sidecar from the repository root. This is a
diagnostic. Registration remains at row 110. `full_port_complete=false`.

The [fourth-proof trial](loop-b.log) failed in Camlp5 at line 177
of the instrumented file. The closing parenthesis was missing.
The [review](review-loop-b.json) verified the failed compiler receipt
and 1,683 inputs. No theorem ran. The [archive](trial-loop-b.tar.gz)
keeps the broken candidate. Trial C was an unexecuted edit.

The combined [trial D](loop-d.log) covered the first seven targets.
It completed 719 events including the first three selected proofs.
`SOURCE_CACHED_CORE_PROJECTION_STEP` stopped at `DISCH_TAC`. Its
three dependents were blocked. The [review](review-loop-d.json)
checked 1,725 runtime inputs and both commands against the
[archived trial](trial-loop-d.tar.gz).

In [trial F](loop-f.log) the projection proof supplies the intermediate
and continuation theorems directly. All seven selected proofs passed.
The [review](review-loop-f.json) checked both receipts, 1,725 runtime
inputs and all 723 events. Execution took 40.745 seconds after compilation.
The [exact candidate](trial-loop-f.tar.gz) also contains a proposed
eighth proof. That structural memo theorem was omitted from the
diagnostic and still requires the full replay. No new registry credit.

## Staged for the next full replay

All [ten source checks](adoption-tests.log) passed. They reconstruct
the trial F bytes by restoring three logging calls and the marker,
verify the original quotations, check the inverse edits and compare
the final memo specialization with its two dependencies. These
checks preserve the eighth proof as an unexecuted candidate.
