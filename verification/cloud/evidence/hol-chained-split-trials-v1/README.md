# Split view, restricted lookup and indexed class readers

The [combined v5 replay](../hol-linux-knot-65-110-v5/README.md) stopped
at row 76. The split-view proof now takes the second conjunct of
SOURCE_FULL_TABLES_WF directly. The lookup proofs unfold the index read
at the application site and use the filter lemma and symmetry directly.
The class-reader proofs contract the functions after extensionality so
rewriting covers both bare functions and applications.

The [five isolated runs](review.json) retain the timeout after 19
statements, three attempts that reached 22, and the successful replay
of all 26 through SOURCE_INDEXED_FROZEN_CLASS_READER_COUNTEREXAMPLE.
No statements or definitions changed. The isolated checks grant no
new prefix credit. Combined replay and registration review remain open.

Verify the [trial archive](trials.tar.gz) and regenerate the successful
script from this directory.

```sh
sha256sum -c trials.tar.gz.sha256
python3 -B archive_grade_trials.py --verify . | cmp - review.json
python3 -B regenerate.py | cmp - regenerate.log
```

All [15 tests](tests.log) passed. [Preflight](preflight.log) identified
46 sources, 288 exports, 102 declarations, four types and 53 commands.
`full_port_complete=false`.
