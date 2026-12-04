The proposed `AguaLArenaPoolCopy0StringQuery` module joins the actual successful
`pool_copy0` invocation to the string representation consumed by name promotion.
It preserves the existing query definition, including its live-slice condition,
original UTF-8 validity, and exact byte-to-word encoding. It is source only.

`pool_copy0_literal_string_query` requires the exact `Fn1314` and `Fn1312`
lookups, original `PoolOK`, an original `StringQuery`, a source offset at least
2^40, and an actual successful finite invocation. The original query's live
bound and unsigned length establish that the original pool top is at least
2^40. The theorem then derives the saved persistent return offset, its low
tier bound, the copied query with the identical original payload, restored
caller locals, and the complete existing `ScratchCopy0Result`.

`pool_copy0_literal_name_context` additionally takes the original physical
`NameStores` and `NameStringSlices`. It derives those relations in the resulting
heap for the same complete graph, and retains every old `StringQuery`. The
existing `grow0_name_stores` and `grow0_string_query` lemmas provide these
consequences only after growth has been derived from the actual call. No final
query, final store relation, growth, slice preservation or payload endpoint is
assumed. No typed-store freshness assumption is added merely to preserve the
physical graph.

The pinned upstream correspondence is the copy branch of
`ConAgua/Arena/PromotePi.lean:292` (`pc_cases`) and the word-slice transport at
line 423 (`piNStr_rel`) into `piNStr_rel0` at line 379. These use
`PromoteCopy.lean:358` (`copy0_facts`). This module does not claim the complete
upstream `ArenaD` relation: only the existing physical name context is lifted.

The actual `pi_nstr`/`Fn1282` control flow, clear/call/restore flag bracket,
persistent interning with transient cross-tier duplicates, recursive name
promotion, scratch reset, termination/fuel sufficiency, native correspondence,
and final full-port audit remain open. Existing frozen sources and the
589-module copy-facts plan are unchanged. Ordinary elaboration, actual
dependency reconciliation, recursive kernel checking and independent runtime
scope review are still required. `full_port_complete` remains false.
