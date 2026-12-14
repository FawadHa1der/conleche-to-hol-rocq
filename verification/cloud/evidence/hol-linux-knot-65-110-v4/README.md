# Rows 65–110 through the memo lanes

The [fourth combined run](build.tar.gz) completed the 52 preparation
commands and replayed the mathematical prefix. The [review](stopped-review.json)
checked all 53 command receipts and their evidence digests. The initial
170,110,735 log bytes matched the preceding replay. The runtime reported
the row 69 unit before loading Source_cached_memo_lanes at row 70.

The search in that unit reached 6,916,772 reported inferences without
a solution to the current goal. The [manual stop](manual-stop.json)
records the live child identity, exact unit and final search. SIGTERM
was sent only to the identified OCaml child after matching the command
and the runner's process identity and start time. The shell exited 1.
The live command exited with signal 15 after 1,071.12 seconds, below
the 2,400-second cap. No new combined proof or registry credit follows.

## Isolated repairs

- The [row 70 diagnostic](row70.tar.gz) replaces the general search in
  SOURCE_CACHED_MODE_LANES with the six actual cache fields. It specializes
  the unary lane theorem at each of the five concrete lanes and uses the
  binary component directly. Five proofs passed. All eight quotations
  were checked. The remaining uniformity and frame proofs depend on the
  full prefix. The uninstrumented stopped run identifies the unit. It
  does not establish which individual tactic was running.
- The [row 73 diagnostic](row73.tar.gz) propagates the middle-expression
  case split to the assumptions in SOURCE_CACHED_ENSURE_SORT_RUN.
  All four exact proofs passed. This anticipates the case-split problem
  in a later unit which the combined process had not reached.
- [Source and planner tests](integration.tar.gz) recover the historical
  hashes by reversing the revised tactics. Seven Python tests passed.
  Regenerated diagnostic ML matches the executed trials. The next combined
  replay still has 46 sources, 288 exports, 102 declarations and four
  types to check, including their actual registry changes.

```sh
python3 -B verification/cloud/diagnose_hol_memo_lanes.py --execute --trace --repair
python3 -B verification/cloud/diagnose_hol_ensure_sort.py --execute --trace --repair
python3 -B -m unittest discover -s verification/cloud -p 'test_hol_knot*.py'
```

The accepted mathematical prefix remains 405. `full_port_complete=false`.
