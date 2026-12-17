# HOL Light replay of rows 167–197

The [driver](driver.log) passed all 25 commands. The [launch](launch-tool-return.json),
[terminal response](terminal-tool-return.json) and [Linux wait status](driver-exit.json)
match the [verified result](verify-driver.log). The OCaml runtime took
756.754 seconds. Its peak sampled RSS was 451,801,088 bytes with at
least 18,794,184,704 bytes of measured headroom. The complete build
and raw log were [archived](build.tar.gz.sha256) and compared with
the live files.

The [reconstruction](checked-replay.json) reproduced the audit and
verified the predecessor review, every command and all 3,546 inputs.
The [independent review](review.py) checked the full prior event
sequence and the registry on both sides of the extension. It compared
the sources and the raw theorem terms, checked the reversible
25-variable map for the constructor and verified 34 abbreviation
snapshots including the addition of nat_pin_set.

The [component review](component-review.json) accepted all 31 sources
unchanged, 155 closed exports and 60 declarations. It found 49 ordinary
and 11 recursive definitions, no new types, and no changes to the
three earlier axioms or 34 rewrites. Registered units increased from
610 to 643. Mathematical sources increased from 507 to 538 of 1,758,
leaving 1,220 in this sequence. The next row is 198.

For a fresh independent check, run the [documented command](../../CONTINUE.md)
with `--check` and without the execution monitor. Compare its output
with checked-replay.json. Run review.py with the same Python interpreter
and compare its output with component-review.json.

The result SHA-256 is `cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42`.
The review SHA-256 is `7c644ac3342e18ccfbce4bb5ef418ab5fb51cedafc31dfb98e8edba5ddb67452`.
This is component credit only. The correspondence and final audit
requirements remain in force. `proof_acceptance=false`, `full_port_complete=false`.
