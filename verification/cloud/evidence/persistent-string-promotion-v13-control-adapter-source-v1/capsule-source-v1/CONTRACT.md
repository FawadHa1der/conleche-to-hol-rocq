# Held V13 capsule issuer and boundary confirmer

Selected pure transformer: `build.draft03.py` (41f3cf701d89bfeef5a191622601ca1c1fdead7c0dbae49e25ced8d119ebb058).
Injected fragment: `extra_closure.py` (630284c3a7ca1e36d85963df747027577eebf8e579f4c4fa8572337590c0c74e).

`transform(role, baseline, parameters, metadata, fragment)` returns source bytes
and a conservation report. It performs no filesystem operations and never runs
the returned issuer or confirmer. Roles are `issuer` and `confirmer`; both require
the same complete, authenticated, explicit source-generation parameters. The
pending parameter file is deliberately unusable. None of the actual future
descriptor hashes or U census values is guessed or copied from a predecessor.

The selected source preserves the exact concrete V8 baseline issuer e283c494 and
confirmer 764d2cd8. It retargets 32 issuer and seven confirmer string occurrences.
All six original issuer helpers and all five original confirmer helpers remain
byte-identical. The confirmer keeps dynamic census equations and its existing
128 MiB exception for exactly its own current `A/physical-capture.json`; other
metadata remains bounded at 64 MiB. The command bootstrap and full terminal
contract are authenticated against the frozen baseline, with only named source
and output-path substitutions permitted. No protocol schema changes.

The issuer additionally has four explicitly conserved insertion sites:

1. Five parameter constants and four exact new helper definitions before the
   original binding read.
2. A finite explicit-control inclusion call before the unchanged pair of direct
   directory censuses. Each directory still has at most 32 regular non-symlink
   direct children. There is no recursive directory or JSON walk.
3. A whole-map validation call after **all** existing template/control reads and
   before the original physical stat census. It verifies exact S_C plus its one
   generated history entry, retains every original pair, rejects conflicting
   hashes, and rejects K, R, boundary/writer output locations, the writer request,
   boundary acceptance, gate, and the issuer's own root-launch directory and all
   descendants. The original fixed review maps, direct directories and template
   reads remain present. No original contribution is silently pruned.
4. An exact expected-U count and byte comparison after the unchanged 16,384-file,
   256 MiB leaf and 2 GiB aggregate checks. U reserves two slots for K and R.

`extra_control_refs` names direct source/control descriptors. `extra_review_maps`
names only explicit shallow `checked_files` authorities, each with a unique role,
exact descriptor, required positive source-review field, and exact map count.
The permitted pass fields are `source_review_passed` and
`fragment_contract_review_passed`. Supplying records are themselves included.
Reviews must not assert execution, proof or completion authority. Every named
metadata buffer is authenticated, strict JSON rejects duplicate/nonfinite values,
and map leaves are declarations only until the original later physical census.
Generation metadata has its own 16 MiB leaf/128 MiB total bound, not a new proof or
runtime payload budget. These are authoring bounds only.

The root must review the concrete additional list and census against the complete
later-stage contract: driver/configuration/census, core2 and other newly required
source/control records are not implicit dependencies. Empty lists are not proof
of completeness. Nested descriptors in a contract do not add physical leaves.
No own-runtime-source hash is embedded; the issuer's source/command clearance
remains in its outer protocol. A future source review whose map includes that
issuer's own runtime directory cannot be expanded into U. Do not create a
review/source self-hash cycle. Source authoring packets may be explicit inputs
only when they do not depend on the capsule they precede.

The pure parameter validator requires explicit root issuers on the fixed actual
capture/scan controls and fixed source-root reviews. Actual schemas and positive
flags are only authenticated parameter declarations here; this source generation
does not independently validate a past terminal or accept an actual run.

The source checks use fictional in-memory descriptors, map contents and actual
records. They never save generated operational candidates or call original
consumer top-level code. The four new helper definitions are separately exercised
only against in-memory callbacks and dictionaries. There is no provider replay,
payload reread, process scan, runtime binding, capsule, acceptance or proof job.

Draft01's 70 checks are retained. Draft02's 80 checks add explicit root issuer,
inert capsule and exact bootstrap/terminal requirements. Parent inspection then
found that draft02's whole-map validation preceded late template reads; draft03
moves it after all reads and rejects forbidden paths in every capsule descriptor
at authoring time. Draft03 passes 85 checks including that late-read regression.

Actual U, K and R byte lengths, all later source/control additions, metadata copy
lifetimes and provider allocation phases remain unadmitted. U under 2 GiB is not
enough: the provider's separate necessary physical bound is 1,947,615,720 bytes,
with K/R and subsequent additions still charged at their actual phases. No total
Python heap/RSS bound or end-to-end proof acceptance is claimed.
