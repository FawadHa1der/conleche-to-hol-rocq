# Bind the byte pipeline checks to the reviewed predecessor

The [driver](../../hol_knot_bytes_retry.py) and [independent reviewer](review.py)
require the retry chain through row 1363. [Both previews](compare.log)
matched the [original plans](../hol-rows-1364-1392-v1/README.md)
byte for byte. The original driver, monitor and review sources remain
available. The [10 driver tests](runner-tests.log) and [12 independent tests](tests.log)
used source plans and fixtures only.

Keep `RESULT1363` and `REV1363` unset until replay,
reconstruction and independent review through row 1363 all pass.
Only then bind the actual result and review digests in both controls.
Use the [matching monitor](../../hol_bytes_retry_exit.py) and require
full reconstruction and `review.py --version 2` on the new result.

`proof_acceptance=false`, `full_port_complete=false`.
