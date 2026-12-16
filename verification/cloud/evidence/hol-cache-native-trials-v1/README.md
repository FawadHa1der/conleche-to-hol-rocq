# Prepare cache, beta and native-reduction proofs together

The [diagnostic](../../diagnose_hol_cache_native.py) prepares all
23 target proofs in rows 111–113 together with 93 prerequisites and
one finite-set module. Use one compiler and one HOL process to locate
the first unfinished proof or search. The [preview](preview.log)
places 482 markers in seven units. No compiler ran for this preview.

The target core lacks MEM_REVERSE. The extension stages a tactic-only
repair for row 115. It proves the ALL property for a reversed list by
induction within the theorem. This leaves the archived provider intact.
The script checks both hashes and requires the inverse to reconstruct
the original bytes. The [extension preview](next-preflight.json)
rechecked the prior result and selected the 56 sources through row
166. It has 320 exports and 154 declaration bodies.

[All 41 tests](tests.log) passed, including the real finite-set trace
mutation cases. From the checkout root, use

```sh
python3 -B verification/cloud/diagnose_hol_cache_native.py --trace
python3 -B verification/cloud/hol_knot_extension.py --build /workspace/.proof-native/hol-linux-knot-111-166-v1 --predecessor /workspace/.proof-native/hol-linux-knot-65-110-v9 --result-sha256 a3eb0eed1d24e52fc251588e99aacf10ea75001143276c0e506bf526ea64efd9
```

To repeat the tests, use a shell with the pinned source archive
available and run

```sh
set -e
s=verification/cloud/evidence/hol-set-audit-trials-v1
sha256sum -c "$s/diagnostics.tar.gz.sha256"
export HOL_SET_AUDIT_LOG=$(mktemp /tmp/hol-set-trial.XXXXXXXX)
tar -xOzf "$s/diagnostics.tar.gz" hol-set-audit-diagnostics/tmpyf6enj7q/evidence/20261214T203136-0c669e7af4694925ab792b150ff9d28e/command.log > "$HOL_SET_AUDIT_LOG"
cd verification/cloud
python3 -B -m unittest -v test_hol_cache_native test_hol_knot_extension test_hol_knot test_hol_set_sources test_hol_set_audit
```

Add `--execute` to the diagnostic for the isolated proof attempt.
The staged tactic and the component extension still need HOL replay
and registration checks. The accepted prefix stays at 451 sources.
`full_port_complete=false`.

## Linux trials a through i

[The independent review](trials-a-i.json) checks all nine terminal
tool returns, both receipts per trial and every runtime input, plus
the exact prefix of the 482 markers. Run `python3 -B review_trials.py`
with the pinned Linux toolchain and source checkout. The trial archives
include the actual staged ML, compiler output and evidence. The sources
of the earlier diagnostic and the candidate tactics are preserved in
[the first bundle](pre-wildcard-tools.tar.gz) and
[the follow-up bundle](candidates-d-i.tar.gz).

The unmodified instantiation proof exceeded the search depth in trial a.
A direct proof passed that point in b, revealing that the pinned HOL
lexer reads the wildcard and its arrow as a single identifier. The
optional `--wildcards` flag inserts one space in four identified
definition literals after the source and theorem checks. It verifies
the byte-for-byte inverse. The original ML and ordinary OCaml pattern
matches stay intact. [43 tests](tests-wildcards.log) passed.

Two searches in c and d stopped at the 120-second limit. Giving the
induction variable a distinct name and specializing the instantiation
lemma before splitting the expression removed the search. Trial e
passed every marked check in rows 111 and 112. The remaining trials
advanced the natural-number simulation, including the two-argument
and successor cases. Trial i stopped in SOURCE_CACHED_REDUCE_NAT_SIMULATION
after 479 complete markers. Its trace shows that simplifying every
assumption with itself erased the hypotheses needed for the next step.

Trial j stopped in the same simulation. Trial k completed all 482
markers and the isolated checks of 23 targets through row 113.
The revised proof splits the option cases again under binders so both
orders of NONE and SOME reduce explicitly. The [staging record](../hol-linux-knot-111-166-v1/README.md)
preserves the candidate sources and their connection to the receipts.

None of these diagnostics registers a new checked prefix.
`full_port_complete=false`.
