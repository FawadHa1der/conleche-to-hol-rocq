# Remaining100 V3 complete toolchain frame

This is a source-only successor candidate. It has not run the producer, the
completed auditor, a proof tool, or a current full-prefix byte capture.
`proof_acceptance` and `full_port_complete` remain false. Root scheduling and
independent review are separate requirements.

The V2 producer failed in predecessor preparation, before command 1 of 106.
Its complete bin/lib check treated the accepted static32 input map as a complete
toolchain inventory. That historical map is selective: it contains 2542 bin/lib
paths. The retained current metadata has 9733 payload paths and 202 directories.
The failure and all V2 controls remain immutable.

The new frame uses two distinct sources of evidence:

* `linux-full-toolchain-inventory-v1.json` (`d84dda8a...302c25`) supplies exactly
  9733 lexical payload names and expected installed hashes. Its installation
  ready record, frozen installer, two recorded successful runs, package exports,
  older Rocq inventory, and source integrity review are separately pinned in
  `hol-remaining100-toolchain-provenance-v1.json`.
* The two equal retained metadata observations in the failure diagnosis supply
  the explicitly selected current types and alias targets: 9728 regular files,
  five direct internal aliases, and 202 directories. The installation inventory
  did not record historical alias identities. This new selection does not invent
  such historical evidence or authenticate current payload bytes.

The five selected aliases are `bin/ocamlc`, `bin/ocamldep`, `bin/ocamllex`,
`bin/ocamlobjinfo`, and `bin/ocamlopt`, each pointing directly to the corresponding
same-directory `.opt` regular file. Raw link text, canonical target, target kind,
and expected bytes must agree. The complete installed lexical set exactly
matches the retained current payload set. All 2542 overlapping accepted static
hashes agree with the full installed inventory.

`hol_remaining100_toolchain_frame_v1.py` first validates the frozen definition
against that entire installation inventory and its repository provenance. At
actual preflight it requires an unaliased selected prefix and bin/lib roots,
then inventories all members through the existing Snapshot. Unknown or missing
members, changed types or aliases, directory aliases, and special files are
refused before prefix payload reads. After that metadata pass, Snapshot trees
bind the complete membership and hash all payloads; each lexical payload must
match its historical installed hash. A terminal shared Snapshot observation
rechecks bytes, identities, and membership. These are finite observations, with
the unchanged Snapshot limitation against a concurrent change-and-restore
between observations.

V3 preserves the accepted242 receipt chains and their original selective byte
checks. Only the new generation's input map is augmented with the complete
canonical toolchain payload hashes and frame/provenance inputs. A conflicting
historical hash is refused. The new frame and installed-inventory digests are
also explicit initial/result/auditor boundaries. Original receipts are not
rewritten or reinterpreted to have captured the new frame.

The producer authenticates the frame during preparation and immediately before
and after each command. The completed auditor uses the same pure frame helper
and performs its terminal shared Snapshot observation after all validation
callbacks. It never imports the producer. This adds substantial hashing and
receipt-input I/O; it does not change the proof command limits or resource
admission policy. Actual elapsed cost has not been measured.

The same contract, 100 unchanged source units, 516 exact exports, ordered opens,
accepted242 origin, 106 command recipe, and resource limits remain selected.
Fresh paths are `hol-linux-remaining100-v3`,
`hol-linux-remaining100-evidence-v3`, and `hol-remaining100-v3.log` under the
existing proof workspace. No new outer launcher or scheduling clearance is
claimed here. Current 9733-file byte authentication, actual proof execution,
and the completed independent audit remain outstanding.
