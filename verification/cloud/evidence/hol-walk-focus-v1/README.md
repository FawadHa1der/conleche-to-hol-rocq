# Guarded HOL diagnostics for rows 138–144

The [selector](diagnose_later.py) combines 37 target proofs covering
Boolean memoization, resolution and parameter walks, split checks,
installation guards and their frame properties. The combined
`all` case uses 38 prerequisite proofs and 519 ordered trace events.
The unverified structural proofs at rows 136–137 are outside the
dependency set. They are neither imported as axioms nor replaced
by stand-ins. They remain necessary for full replay.

The [four source tests](tests.log) check seven selections, their
dependency guards, quotation and pin mutations, candidate collisions
and disabled trace attempts. They render the source units without
running HOL. The actual command also checks the named dependencies
against the pinned runtime.

Restore the selector and [tests](test_later.py) in
`/workspace/.proof-native/hol-later-after-eq` alongside the preceding
diagnostic directories and the original staged modules. From the
repository root run

```sh
export PYTHONPATH="$PWD/verification/cloud"
s=/workspace/.proof-native/hol-later-after-eq
python3 -B "$s/test_later.py" -v
python3 -B "$s/diagnose_later.py" --case all
```

Use `--execute` separately for the supervised diagnostic. A failure
blocks only the selected proofs depending on it. Full registration
requires the complete replay. `full_port_complete=false`.

## Supervised results

[Trial A](review-walk-a.json) passed 36 of 37 targets. The last proof
at 144.6 raised a tactic list length mismatch. [Trial B](review-walk-b.json)
replaced its fixed two-tactic list with a choice of the applicable
header or value frame lemma after the split. All 37 targets passed
in 20.386 seconds with 38 prerequisite proofs, 519 completed trace
events and 1,734 runtime inputs. The 30 tactic edits preserve the
original quotations. The two archives compared to the source and
build directories. Check their digest sidecars from the repository
root before restoring them at the original paths.

Run `python3 -B review.py` here after restoring the trials and pinned
inputs. The [review](review.py) verifies both receipts per trial and
reconstructs the successful and failed events against the dependencies
of each proof. Both attempts, including the earlier failure, are kept.
These are isolated diagnostics. Full loading, registration and export
checks remain pending. `full_port_complete=false`.
