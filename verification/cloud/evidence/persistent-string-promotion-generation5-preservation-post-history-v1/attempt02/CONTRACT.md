# Retained post-archive history delta

This packet derives historical process records from preserved metadata. It does
not inspect current processes, execute an archive or proof command, read archive
payloads, or finalize compiler admission.

The prior 466 leader records and 38 controls remain unchanged. Receipt
`adfb505d…` adds leader 109919 with recorded parent 109916. All five raw ancestry
rows are reparsed by the pinned strict parser: 109916 → 109915 → 109914 → 109912
→ 599. The four per-attempt ancestors are added; shared executor 599 is excluded.
The resulting history has 467 unique leaders and 42 controls. No PID arithmetic
or fabricated process observation is used.

Actual session 64642 has its complete start and two poll returns, ending with
exit zero. The frozen poll wrappers lack local collection timestamps. The
validator adaptation is restricted to that exact three-chunk vector; it retains
all raw result, session, command, top-last, stdout and exit checks. It validates
the enclosing start/outcome/collection times without inventing poll timestamps.
The original collection and root's failed strict-timestamp review remain intact.

All five raw job evidence files are copied and hashed. The 2,550 receipt input
declarations equal the preflight map plus its three emitted metadata files.
The 2,482 recipe input declarations remain covered. These are descriptor joins,
not new payload reads. Root's separate archive hash and actual-review record are
bound as metadata; this packet does not independently hash or decode the archive.

`preservation-job-fragment.json` uses the existing exact later-history job fields.
It describes only the successful archive command. A future root history must
retain the complete earlier job vector, add failed session 73700 with all 115
receipts and its final preservation disposition, and then include this fragment.
The new generation5 collection route and exact stopped-receipt `-15` route still
require their separately reviewed successor. This delta is not that authority.

The original `collect.py` and its partial retained metadata are unchanged. Its
saved stderr identifies a comparison between two different request shapes.
Its original tool return is unavailable after the restart; no exit code or
synchronous-session claim is invented. Attempt02 succeeded with 79 metadata
checks, retained as actual tool return `2bc213`, exit zero. Integration descriptor
generation succeeded as `8a6e77`, exit zero.

`future_admission_anchor_finalized=false`, `fresh_current_absence_observed=false`,
`whole_generation_preservation_accepted=false`, `proof_acceptance=false`, and
`full_port_complete=false`.
