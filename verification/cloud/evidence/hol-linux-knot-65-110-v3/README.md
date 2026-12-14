# Replay of rows 65–110 reached the cached depth proofs

The [build archive](build.tar.gz) preserves all 53 command attempts.
The process survived a [terminal disconnect](connection-observation.json).
The first 52 commands passed. In the last command HOL Light finished
the stage 3 prefix, loaded the arithmetic helper and reached
Source_cached_key_depth (row 69). The Linux monitor terminated the
process at 1,200 seconds during a proof search. No row in this batch
gets mathematical credit. The accepted prefix remains 405.

## Timing and retry scope

The [comparison](timing-comparison.json) found that the 170,110,735 bytes
common to this run, the interrupted v2 log and the stage 3 log matched
exactly. For 49 identical compilation inputs the median ratio of elapsed
time to v2 was 2.57. The remaining compilation input was the reviewed
worker proof edit. The earlier complete stage 3 replay took 530.79
seconds. This full extension outgrew the time budget inherited from
stage 2.

The next 53-command trial allows 2,400 seconds only for the combined
live process covering rows 65–110. It keeps the 7,200-second overall
deadline, 1 GiB RSS cap, 7 GiB memory reserve, 8 GiB disk floor and
all per-command and proof checks. The earlier runners and evidence
stay unchanged. The [review tool](../../check_hol_knot_replay.py)
requires a completed replay, regenerates the command sequence and
reconstructs the registration delta from the logs.

The search in row 69 merits a separate diagnostic. For the successful
sum branch of SOURCE_CACHED_UNARY_DEPTH_SUC the proof needs the equation
for f d e to apply SOURCE_UNARY_FRAMES. Substituting that equation into
the goal alone loses the hypothesis. The revised tactic keeps it in
the assumptions through the result split. The selector verifies that
undoing the edit restores the archived source byte for byte. The seven
selector tests preserve all 288 theorem quotations. The [isolated trial](row69.tar.gz) checked all nine exact propositions
from SOURCE_CACHED_KEY_FRAME to SOURCE_CACHED_BINARY_DEPTH, including
the revised proof. The full trial still requires replay.
`full_port_complete=false`.

```sh
python3 -B verification/cloud/diagnose_hol_cache_depth.py --trace --execute
python3 -B -m unittest discover -s verification/cloud -p 'test_hol_knot*.py'
```
