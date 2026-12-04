# Persistent string promotion 694-module launch successor V2

This packet prepares source, request and resource metadata only. It does not
launch a proof job, inspect a build/prefix/object, replay a live origin receipt,
acquire a proof lock, or grant execution/acceptance/full-port status.

Root preserved the failed first 694-module generation and recorded its sole
authorized source repair in `name-live-slice-kind-repair-v1.json`, SHA256
`a152d5a84f1429957fcc810f7c92c38e9ab8ed41a13e14d254410147d0fdeaf1`.
The new source explicitly binds `(h:handle NameKind)` in `grow0_name_memory`.
The unannotated theorem did not elaborate: the conclusion used `encode h`
without a term that fixed its implicit kind. We make no claim that the old
statement elaborated or had a previously accepted polymorphic theorem type.

The intended name-only argument is witnessed by the original
`n_denote_aux_memory` helper's conclusion `nDenoteAux st fuel h` and the explicit
`(h:handle NameKind)` parameter of `nDenoteAux`; the canonical helper likewise
uses typed `nDenote`. The proof script and conclusion text are unchanged. An
exact single header replacement reproduces the repaired source byte-for-byte:
old SHA256 `bccf4d56c8ac60dd1d999ee49ec982baf29b27998cc66a7008d47a109c21dc94`,
new SHA256 `3e78d1fa9113b13d221a9d20afe18c8d2170bdaf3ed6fbe0bbbb7799e35b4d1d`.
The historical source is read from a frozen repository source snapshot, not
from the failed build. The failure archive/manifest is referenced only through
root's repair record and is not reopened or independently audited here.

The new V2 dependencies/pins retain the identical 694 modules, 6,675 import
edges, order, targets and every row field, except this one canonical source
hash. All 693 other current source hashes match the old map. The old V1
694 launch packet and old 855 F4 source plan/pins remain immutable historical
records. No larger successor map is prepared by this task.

The new build name is `/workspace/.proof-native/linux-persistent-string-promotion-v2`.
It is only a literal future destination in this source packet; its absence is
not inspected here and the directory is not created. The literal driver stays
frozen `rocq_extend_partial_v3.py` SHA256
`0e7ad07f9dd7793d0dafed45026bcf71df2aff287386f9954a8e5a60d3590417`.
Only plan, pin and build paths change in the argv and expected request. Exact
producer argparse serialization, including float-valued resource fields and
its trailing newline, is checked against the frozen read-only reviewer.

Reuse is rederived from the reviewed ORIGINAL partial583 metadata and its
independently anchored 1,154-entry source/object inventory. Current source
hashes, original reviewed imports and the complete dependency closure must
agree. No failed 628 or 694 generation is an origin; no live original object,
certificate, prefix or archive is opened. The expected partition remains
577 original copies and 117 fresh compiles, with the repaired module in the
fresh set. This is a source/metadata derivation, not a current object audit;
the real producer must replay its complete origin verifier at launch.

The exact existing resources remain unchanged: 114 fresh modules at 4 GiB /
300 seconds, three historically pinned string modules at 1 GiB / 45 seconds,
and the whole 694-module recursive kernel at 4 GiB / 3,600 seconds, with the
same 7 GiB reserve and monitoring/admission rules. The per-source schedule
changes only the repaired source's hash, not its policy. Sampling is not an
allocation reservation or hard cgroup limit.

Independent source/launch review and root's concrete launch decision remain
required. Root must check the new destination, current resources, runtime and
original receipt chain, and use an outer launcher pinned to this V2 packet.
No historical launcher or queue is modified here. The repaired theorem is
still an unchecked source candidate; correspondence, recursive promotion,
physical reset, native proofs and final audits remain open.
