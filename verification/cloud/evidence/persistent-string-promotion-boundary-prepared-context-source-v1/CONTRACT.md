# Retained preparation reuse, source fragment

The existing writer keeps its first seven-value prepare return alive, then calls materialize, which calls prepare a second time. With a provider this would create overlapping Memory/owner/index lifetimes; the snapshot also holds a cycle back to Memory. Deleting a variable or relying on garbage collection cannot establish release.

The additive MAT successor will seal its exact returned seven-tuple after preparation and retain the same Memory/provider. Its materialize entry will accept an explicit keyword-only prepared_context. Omission prepares once; provision requires reuse_prepared_context and does not call prepare. The reviewed writer will pass its first returned tuple. The helper's materializer.validate phase will receive that same retained provider explicitly, check the same pins and immutable byte objects, and refuse a poisoned or previously used phase.

The fragment checks tuple, binding and buffer-map identities, complete map membership, unchanged binding/result digests, identical original byte objects, exact generated history, and the existing independent prepared snapshot predicate. It never constructs Memory, creates a provider, mutates physical maps, reads payloads, authorizes execution or claims filesystem identities. Scope dictionaries are the original reviewed prepare return; this is a contract between reviewed local callers, not a sandbox for arbitrary Python code with attribute mutation access.

History is constructed before the one owner is created. Provider policy, complete summary fields and phase coverage remain separate mandatory integration checks. Result/binding JSON digest checks create transient encoding buffers; the final phase admission must account for these and for all metadata/index allocations. This fragment alone does not establish2GiB feasibility.

No materializer or writer has yet been generated from this fragment. Current sources, failed attempts and all proof requirements remain unchanged. No actual preparation, native read, proof job or gate has run; full_port_complete=false.
