# HeldReadPhases tactic repair v2

Root authorized this exact one-line repair only after the entire failed
build was archived and independently checked. The archive SHA256 is
`4c1d9c39f2dfac7372e9bdcb9c640e0308ff4107a2270ee20ddb8340f4b7ee38`;
archive review SHA256 is
`7a625463bd785b44306a532cf572844afd52be7e9f6a84d5276a765003ab199b`.

The failed source remains `a29f248c…` in the preserved build, its archive
controls and this directory's `before-SourceSchedulerQueueActorHeldReadPhases.v`.
The current/repaired source is exactly
`9efdaae1fa7e2f453fce1e6ebd99975db6e19d18d38ec0d8d733f3759f9c134d`.
`tactic-only.diff` changes only line 181 in `returned_protocol`, normalizing
the equality before rewriting it into the active-caller hypothesis:

```coq
change(Q.actors V q who=Q.Ready(next value))in At;
```

The old equality is definitionally the same expression. No theorem
statement, premise, definition or import changes. Source outside proof
blocks is byte-identical. The original compiler failure was rewrite
matching, exit 1; no HeldReadPhases object was produced. Later proof
scripts are not certified by this repair and may expose further failures.

The complete 1,715-module and 1,722-module dependency plans and pin maps
have new v2 files. Each differs from its immutable v1 counterpart only in
the HeldReadPhases source-hash field. All target order, paths, dependency
edges and other module hashes are identical. This directory preserves
both before/after pairs. Intermediate v1 plans remain historical artifacts
pinned to the failed source and must not be silently relabelled or reused
with this repaired source.

`source-preparation.json` (`5484fe88677fcbe031ab07262dbaa112bcbb0d012653dee2ec6ca2c32c80bab2`)
binds the exact source, plans, pins, diff, diagnosis and archive lineage.
Its checks also rehashed all 4,440 historical Main sources and all six
other drafts unchanged. `prepare.py` performs only source/metadata work.

No compiler, coqdep, kernel or shared proof lock was used for the repair.
Independent source review and subsequent root-scheduled compilation/kernel
audit remain separate. The old 269 successful compilation markers do not
constitute a completed full-origin kernel result. `proof_acceptance=false`
and `full_port_complete=false`.
