# D12 binder and capture-builder source retarget

The selected pure generator preserves every binder and capture-builder function byte. It retargets only the required constants and source descriptors, and derives a small parameters JSON containing the three reviewed MAT9 dependencies. The generic downstream builder is unchanged. See `API.md` for exact staged inputs, outputs, bounds, and exclusions.

Author tests passed 317 checks and rejected 138 invalid cases (`b13a3e`, session2114, terminal `8b8998`, exit zero). The guarded API calls performed no file I/O, imports, execution, or process operations. Tests independently reconstructed every emitted source byte, checked all 15 binder and 14 capture definitions, the 13 sessions, six baselines, full11/closed24 predicates, unchanged downstream source, three-field parameter change, strict JSON, source/root/peer joins, cross-stage conflicting declarations, and future-output exclusions.

Positive driver and binder clearances in the tests are explicitly fictional in-memory fixtures. They were not written as authority records, and no emitted module was executed. The tests used actual immutable source baselines, root path choices, and canonical MAT9 source/peer/root metadata. Fixture output hashes in `regression.json` are test evidence, not actual canonical output descriptors. Production driver, binder, and proposal records remain pending.

Draft01 was retained uninvoked after static review requested explicit MAT semantic-schema/source and compiler/gate/preparation scope joins. Draft02 adds those checks; it changes no emitted operational function body. `SOURCE_FINDINGS.md` preserves that review history. No actual binding/history construction, capture-source generation, canonical placement, provider, materializer, or proof execution occurred.

This packet grants no runtime or proof acceptance. Full-port completion remains false. Root alone may supply actual upstream descriptors, review held source outputs, place them, and later construct bindings/history or generate capture sources under the existing separate protocols.
