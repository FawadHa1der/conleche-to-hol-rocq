# Source review before pure tests

Draft01 was preserved without invoking either staged API. Independent static review confirmed the intended literal-only source edits, unchanged function bodies, and separate authenticated-read and declared-map ledgers. It identified that MAT-specific review validation should also bind the actual semantic V8 schema and explicit `source` descriptors.

Draft02 adds only those MAT-specific schema/source joins and the actual compiler/gate/preparation false-authority predicates. The actual canonical MAT9 peer87f814af and rootad3dc387 were inspected as bounded source metadata; their exact peer28/root29 maps match MAT9 plus all27 source roles. Driver and binder reviews retain the existing generic source-clearance contract: exact expected source role, passed review, false authority flags, and an authenticated root-to-peer join. No new schema names are imposed on those existing generic records.

Source descriptors consumed by either stage and leaves declared by review maps are subject to output/cycle exclusions. Extra bounded source buffers may be supplied but are not read or selected unless referenced. This permits nested rederivation of the binder while the already placed binder is also supplied for stage2; it does not recursively expand any review map or confer authority on an unused buffer.

No provider, baseline binder, capture-packet builder, materializer, or proof source was executed by this inspection. No target source, binding, history, request, or positive authority record was written.
