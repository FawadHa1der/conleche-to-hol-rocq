# Stored LFP data and the preceding resolution proofs

The [independent source review](offline.json) matched all
[shared fields](compare.log) of the [runner preview](../hol-lfp-runner-v1/preview.json).
All [eight review tests](tests.log) passed. These include altered
instruction receipts, swapped projections of identical type and
a changed quotation. The [reviewer](review.py) checks cumulative
input maps one command at a time and compares exact digests before
advancing. This avoids retaining all earlier input maps in memory.

The [predecessor check](preview.json) verified the five original
results and produced a schedule of 194 commands. To reproduce it
before a fresh launch from the repository root, use

```sh
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -B -u verification/cloud/hol_knot_lfp.py --build /workspace/.proof-native/hol-rows-356-567-v1 \
  --through110 /workspace/.proof-native/hol-linux-knot-65-110-v9 a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9 \
  --through166 /workspace/.proof-native/hol-rows-111-166-v8 8e91b39bb52c303eba1396aed8ce5109a92756a958764db0f1b052b6206dea5d \
  --through197 /workspace/.proof-native/hol-rows-167-197-v1 cb7287bd77aded3dd06820bf6d632b49c5901aa2b51948050818a8493d47ad42 \
  --through286 /workspace/.proof-native/hol-rows-198-286-v1 393bc17bfa040b60ead8c8c66f15d27a26a32aeabd54d6f59d3fb0788c6e8997 \
  --through355 /workspace/.proof-native/hol-rows-287-355-v1 6678900ac8cec6c160f8d8a75868e00751561d67a6781ef590057d9e3f3a3366 \
  --review-sha256 cb973a0d3f3cb663b1ddf4fcdffdea0becb2f824d494bb7f67846762b0633bba --last 567
```

A successful replay still needs a checked Linux process exit,
reconstruction with `--check`, exact receipt and source checks,
the complete type and definition delta and an independent review.
The request includes 810 exports, 78 direct definitions, 29 recursive
definitions and both witnesses for the 15-field datatype. These are
source counts. The registry delta needs the actual runtime state.

`component_replay_accepted=false`, `proof_acceptance=false`,
`full_port_complete=false`.

## Superseded before launch

This directory contains a preview only. The [next request](../hol-rows-356-567-v2/README.md)
retains all 194 commands and the same source, observer and continuation
hashes. Its runner hashes large files concurrently for each input sweep.
For reproduction of this original preview use commit `248e11767`.
