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
