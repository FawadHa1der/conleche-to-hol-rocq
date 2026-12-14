# Retained metadata verifier contract

`verifier.draft02.py` is a pure function module. `verify(parameters, metadata)`
accepts exact immutable bytes keyed by a closed finite path set. It performs no
filesystem reads or current identity checks and follows no captured input paths.
No request, acceptance, operational output or positive actual review has been
created by this source packet.

Parameters have six explicitly fixed future metadata anchors: root preparation
acceptance, capture full11 collection, capture outcome, confirmer full11
collection, synchronous issuer tool return, and root quiescence. Every anchor
needs the SHA256 of an actual retained artifact. The four size exceptions are
exact observed lengths for inventory, both journals and preparation result; each
must remain at most32MiB. Every other permitted leaf remains at most16MiB. None
of these future hashes, session IDs, poll counts or exact lengths is supplied by
this source review.

A future root metadata reader must first authenticate the capture collection
anchor, obtain its actual `collections` length q, and obtain the explicit
`metadata_domain`. It must retain every named file once, check regular single-link
leaf identity before/open/after and exact size limits, and authenticate known
fixed/anchor/acceptance-map hashes. It must never recursively expand a JSON map.
The pure verifier checks exact equality of supplied keys with that domain and
rechecks every fixed source and actual anchored digest. `q <=26` is only a
necessary directory-budget condition; all real auxiliary children still count
against the independent32-child launch-directory cap. No evidence may be pruned.

The capture full11 checker is extracted unchanged from fixed post source35d7.
The confirmer full11 checker differs at exactly one AST expression: its stdout
uses default `json.dumps(outcome)` rather than compact sorted `canon(outcome)`.
The eight expected fields are constructed in the concrete confirmer's exact
insertion order. Raw actual returns are never changed. Sessions may be null only
for a synchronous terminal with no polls, as the fixed validator requires.

The root-approved confirmer command is the fixed Python executable with `-I -B`
and the exact placed `root-launch-v10/confirm-preparation.py`. The root must hash
that source and ensure quiescence immediately before dispatch. Its full11 record
uses schema
`persistent_string_promotion_boundary_preparation_confirmer_actual_tool_terminal_collection_v1`
and path `root-launch-v10/acceptance-tool-terminal-collection.json`. No separate
future command is inferred from retained output.

Inventory, both journals and bootstrap observation predicates come from the
retained historical independent verifier, with only the concrete census changed.
Draft01's bootstrap observation variable shadowed its immutable metadata argument;
draft02 names the parsed list `captured_metadata`. The failed design remains
preserved and has no actual approval. History uses13jobs,704leaders and68controls;
V13 historical summary validation consumes the exact inventory, preparation and
history bytes already authenticated by this verifier.

Successful actual retained-metadata verification would still grant no current
process absence, independent final boundary acceptance, gate, compiler launch,
proof acceptance or full-port completion. `full_port_complete` stays false.
