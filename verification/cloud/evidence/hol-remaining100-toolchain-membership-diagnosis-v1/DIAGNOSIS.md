# HOL remaining100 preparation failure diagnosis

The collected outer session18897 is parent-reported as exit1/producer_failed.
The actual producer log shows a failure in `prepare`, before command1 of the
106-command recipe. The selected remaining100 build and evidence destinations
were absent at exact-path metadata checks. No remaining100 command receipt,
compiler run, proof execution or theorem failure is implicated.

The call chain is `rebuild_hol_remaining100_v2.py:40` → `prepare:23` →
`hol_remaining100_evidence_v2.py:253`, raising:

    ValueError: unrecorded selected-toolchain artifact

That guard enumerates all selected-prefix `bin` and `lib` members and requires
each non-directory member's canonical target or lexical path in the accepted
static32 result's input map. The result still matches its pinned hash
`d8095cd7a238210092cd36dafdfa244d41bbceda491d1bbf38384f993ca9f389`.

Root subsequently authorized a read-only metadata enumeration of those exact
two roots. The reviewed Snapshot.tree calls Snapshot.inventory and then hashes
every non-directory file. This diagnosis used only the same Snapshot.inventory
pass, avoiding that broad byte read. Two passes produced identical complete
lexical/kind/canonical-target maps and path identity observations:

| Selected root | Entries | Directories | Non-directories | Unrecorded non-directories |
|---|---:|---:|---:|---:|
| `bin` | 65 | 0 | 65 | 0 |
| `lib` | 9,870 | 202 | 9,668 | 7,186 |

All 7,186 mismatches are regular files, not directory symlinks. The first current
mismatch in the helper's traversal order is
`/workspace/.proof-native/opam/conleche-linux/lib/findlib.conf`, with both its
lexical and canonical name absent from static32 inputs. It is 262 bytes, SHA256
`250232087c23c65fecb5c7b60c6c3c23fb658cfe7d3b388190278642de3ffc76`.
Its retained configuration names the selected prefix's `lib/ocaml` and `lib`
search paths and `.opt` compiler tools. Only this selected suspicious extra's
content was read/hashed; no library object or tool binary was read by this
diagnosis. The original traceback does not identify a path, so this is the
first **current reproduced** mismatch, not a retained historical failure-path
observation.

The underlying source-level mismatch is concrete. The historically pinned
`bootstrap_hol.py:75–81` collects `prefix/bin`, the OCaml stdlib, the three
selected package directories and `prefix/lib/stublibs`. It does not collect all
of `prefix/lib`. Static32's input map reflects that: its 2,482 recorded lib
entries are confined to `ocaml`, `camlp5`, `camlp-streams`, `zarith` and
`stublibs`; the full map contains 3,754 inputs, including 2,546 under the prefix.
The new predecessor guard treats this selective historical input map as a
complete current `bin/lib` inventory. For example, findlib.conf is outside the
historical collector's selected lib subtrees. No evidence here establishes
whether every other unrecorded member existed at the historical run.

The minimal prospective remedy is a separate source-reviewed toolchain frame
for the new producer: authenticate the complete intended bin/lib membership,
bytes, aliases and relevant configuration/provenance, while preserving every
historically accepted input hash and the original HOL242 proof origin. The new
guard must check that complete frame and still reject unexplained additions,
replacement, escape or configuration changes. Merely adding current paths to
an allowlist, deleting the full membership check, silently ignoring the other
packages, or rewriting the accepted static32 input map would not establish the
required boundary. No HOL theorem source change is indicated. Exact new
producer/helper/plan hashes and a fresh reviewed launch/evidence path would be
needed before any retry.

Before such work, preserve the collected outer outcome/log, launch preflight,
absence of both uncreated destinations, frozen source/plan/helper identities,
the pinned static32 result, complete current metadata/mismatch lists and the
findlib.conf bytes/identity. Root owns collection, process absence and the
broader preservation decision. This diagnosis creates no archive, mutates no
failed or accepted tree, repairs no canonical source, runs no producer/auditor,
scans no process, acquires no proof lock and grants no acceptance. Metadata
equality across two passes is finite evidence, not an atomic filesystem snapshot.
