# Finite V8 boundary materializer V3: retained Python alias

This is a source-only adapter successor to frozen V2 `c0a124fe`. It changes only
the RetainedSnapshot class. All other29 functions/classes and the remainder of
the module AST are identical. The V1/V2 packets remain unchanged. Their full
boundary contract continues to apply except for the narrow snapshot-label
handling described here. This packet grants no execution or source-review
authority and does not run prepare, materialize, a gate, guard, archive decoder,
compiler, proof job or current process/resource/lock observation.

The exact V6 native plan declares
`/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3`.
Its retained native receipt declares canonical `python3.12` instead, with the
same complete SHA256. The other six input keys/digests agree. Unchanged V6
legacy_predecessors lines338–339 first call snapshot.file(path,digest), then
snapshot.bind(path) and use the returned canonical label in the receipt input
map. Actual Snapshot.bind returns lexical/resolved labels and its files map
records lexical reads. Physical resolution is a separate runtime observation.

The root-authorized finite metadata witness is `dd900fec`; author reproduction
`v2-alias-refusal.json`39fb61e9 binds those exact records and extracts the unchanged
V6 loop. Seven fictional buffers have their true SHA256 values; only the
fixture PYTHON_SHA constant is rebound, explicitly, after its production value
is checked. The unchanged V2 adapter raises ValueError("finite file domain").
The expected failure and exact tool request/return are preserved before V3 was
built. The real interpreter or physical alias was never opened. This is a real
adapter incompatibility supported by source and finite metadata, not evidence
that the actual interpreter bytes were independently observed here.

Only the exact lexical python3 string is recognized in RetainedSnapshot. Its
bytes come exclusively from the existing canonical PYTHON entry in Memory.
The adapter requires that canonical entry's pinned PYTHON_SHA, checks any caller
expected hash, requires primitive bytes and rehashes the returned full buffer.
Unknown/near aliases, absent/conflicting canonical pins, wrong expected hashes,
nonbytes or modified canonical buffers refuse. No filesystem resolution,
fallback read, alternate interpreter or new input entry is introduced.

bind(alias) authenticates canonical bytes and returns (lexical alias, canonical
python3.12). It does not add a lexical alias file observation. Alias read returns
bytes, read(retain=False) and file return the digest, json uses unchanged strict
JSON, and lines retains V2's exact LF byte slicing and UTF-8 behavior. Those
reads add the lexical alias digest to the existing shared files observation
map only after canonical byte authentication and reject a conflicting prior
alias observation. Canonical authentication also retains its existing canonical
Memory.files entry. Thus this is an authenticated-byte observation map, not a
claim that a physical snapshot independently opened both labels.

The alias is never inserted into Memory.pins, Memory.buffers or Memory.inputs.
Descriptor, Memory, V8 Inputs, full V6/V8 source predicates, original command
input keys, recipes and root input maps remain unchanged. Direct Memory alias
access still refuses, even after a snapshot alias observation; V8 Inputs still
rejects alias input maps and alias accesses. Complete boundary/gate input refs
continue to derive from canonical Memory.pins. The adapter adds no authority to
change the recorded native plan/receipt maps or root's986 mandatory map.

Canonical RetainedSnapshot behavior is conserved. V2 lines authenticated the
full retained buffer before yielding; V3 preserves that behavior and does not
claim the physical Snapshot's exhaustion-time identity/read observation. The
existing physical-identity, independent reread, actual snapshot closure, fresh
absence, resource, issuance and dispatch requirements remain root/guard work.

All164 focused regressions passed:70 positive and94 refusal checks. They cover
the exact V6 loop, unchanged V8 Inputs, canonical behavior, every alias accessor,
primitive expected hashes, real buffer rehashing, mutated/missing pins, buffer
types, nearby names, lexical observations, strict JSON and LF/UTF-8 behavior.
These tests execute only selected source predicates with fictional buffers.
They do not establish a valid full historical boundary or actual alias identity.
Baseline V2 component results are preserved and not rerun; exact AST conservation
supports reuse for unchanged functions only. Independent and root source review
of this successor remain required before a finite actual preparation.

Unchanged finite limits remain8192 files,256 MiB per leaf and2 GiB total. Archive
representations, false scope flags and preserved historical evidence are not
changed. `proof_acceptance=false` and `full_port_complete=false` remain fixed.
