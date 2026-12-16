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
