# Both ROM name traversals on the same choice stream

The [unlaunched loop selection](../x64-rom-names-loop-v1/README.md)
extends to three targets and 1,694 modules. The [two planners](compare.py)
agree on all [24,698 imports](comparison.json). All 18 new files
are pending compilation against the verified Eq return origins.

The seven instruction rows match [the pinned ELF](inspection.json),
the Rocq literal and linked chunk 223 at offset 850. The branch to
ca_exhausted occurs after six steps. The call on the other path goes
to rom_names_to with count 16 and index 55, with return at 2125364.
After a first success the proposed proof uses its returned RAX and
the exact machine counter. It records indices 55–70 for a successful
second traversal. It allows errors and physical exhaustion.

On the source side the second top-level traversal restarts at the
parent depth. The continuation is entered at the physical reader
result. Establishing that result for the original first reader on the
presized heap remains open.

Reproduce the static checks with

```sh
python3 -B verification/cloud/evidence/x64-rom-names-pair-v1/compare.py
python3 -B verification/cloud/evidence/x64-rom-names-pair-v1/pair_bytes.py
```

The byte comparison gives no execution or kernel credit.
`proof_acceptance=false`, `full_port_complete=false`.
