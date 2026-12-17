# Preflight for HOL rows 716–1001

The [source-only preview](runner-static.json) selected 286 existing
sources, 776 exports and 98 declarations. No new datatype or relation
registrations are expected. The [39 runner and regression checks](runner-tests.log)
passed. Reproduce them from verification/cloud with

```sh
python3 -B hol_knot_decoder.py
python3 -B -m unittest -v test_hol_knot_decoder_segment test_hol_knot_decoder test_hol_knot_irun test_hol_knot_inductive
```

The [runner](../../hol_knot_decoder.py) calls the previous segment's
relation-aware reconstruction before it stages any new units. It
compares all three previously reviewed relation witness digests
with the actual theorems in the replayed audit. Its protocol includes
earlier relation and abbreviation records and checks the transition
between complete states. The [new segment](../../hol_knot_decoder_segment.py)
checks the inherited relation and requires every further registration
to be explained by an ordinary source declaration.

The previous result and review must be authenticated and pinned
before execution. This source preview gives no replay credit.
`proof_acceptance=false`, `full_port_complete=false`.

## Independent source checks

The [second preview](offline.json) agrees on [all 17 shared fields](compare.log),
including the plan, observer and continuation hashes. The schedule
uses 284 commands. The independent [reviewer](review.py) and
[semantic checks](decoder_review.py) passed [14 tests](tests.log).
Run these checks from this directory with

```sh
python3 -B review.py --offline
python3 -B -m unittest -v test_review
python3 -B compare.py
```

The preview excludes live predecessor authentication. This batch
has not been launched.
