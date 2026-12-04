# Failed Main prefix archive sidecar correction V3

V3 is a separate source candidate. The prior actual preparation exited 1
before creating its destination, because V2 rejected the retained archive's
`preservation/inventory-before.json`. No proof tool ran in that attempt.
The archive and all V2 sources, reviews, recipes and failure observations remain
unchanged. V3 does not resume that attempt or accept the failed Main run.

The pinned historical preservation writer first inventories the complete
generation and external inputs. After adding those members, it adds the exact
before-inventory file as a final member. That file is deliberately outside its
own `entries` mapping. V2's synthetic archive omitted this member and therefore
failed to expose the mismatch between its verifier and the actual writer.

The only semantic verifier change recognizes this one mandatory sidecar. It
must occur exactly once under the literal name, be a regular nonlink file with
no sparse representation, and have the exact size and SHA256 of the pinned
`inventory_before` reference. It cannot also appear as an ordinary inventory
entry. Its mode, UID, GID and mtime must match the bound inventory file. The
complete logical member set remains the inventoried entries plus precisely
this sidecar; other preservation members and namespaces are rejected.

The mtime comparison follows the actual historical Python PAX writer: the
single `mtime` PAX field must equal `str(stat.st_mtime)`. This float-derived
decimal representation does not preserve every original nanosecond. The
auditor separately retains the inventory file's inode, nanosecond mtime/ctime,
size and byte hash through its inherited binding and final recheck mechanism.
V3 does not claim greater archived timestamp precision or change the existing
generation/external-member validation contract.

The common validator, preparation/execution producer and completed-result
auditor are separately named V3 files with new source pins. Newly emitted
request, environment, copy, preflight and result schemas are V3. The immutable
origin specification still has the V2 input schema because its fields, failed
origin, closure and nine anchored references are unchanged. Every historical
success-only validator, shared runner, toolchain rule, three-command recipe,
resource cap, private environment rule and false acceptance/usability flag
remains in force.

The V3 synthetic fixture now reproduces the actual writer's sidecar placement.
One inherited missing-source attack is adjusted to reserialize that sidecar
consistently with its intentionally pruned inventory, so it still reaches and
tests the original provenance rejection. Eighteen additional fake-only cases
cover the actual-layout positive and V2 failure reproduction, missing or
duplicate sidecars, extra preservation files, wrong names and path aliases,
symbolic/hard/directory links, wrong bytes or size, mode/owner/mtime mismatch,
and extra PAX metadata. All fake runners forbid real process creation, proof
commands, locks and reads under live proof/resource paths. Test results are
recorded separately from source review and actual execution.

The source-code freeze does not authorize a launch. Independent and root
review, fresh concrete launch controls, measured resource admission and exact
terminal collection are still required. No actual V3 preparation, dependency
command, recursive kernel check, certificate, future reuse or correspondence
is claimed here. `usable_as_origin=false`, `proof_acceptance=false`, and
`full_port_complete=false`.
