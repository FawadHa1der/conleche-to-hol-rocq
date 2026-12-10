# Additive V2 correction

Frozen V1 remains unchanged. Its admission input map only had a subset check, so an omitted entry could pass. It also required positive tree_count for both auditor and guard snapshots, but the guard never calls Snapshot.tree and correctly returns zero trees.

V2 uses a fresh TrackedSnapshot only for guard accesses. It seeds the explicit activation, recipe, guard, root guard review, producer plan and recovery certificate reads; adds the root guard review checked map; lets the unchanged selected pure recovery functions track every reached metadata reference; adds activation fresh absence and the final explicit PURE_PINS reads. Outer-review, concrete, report and later post-validation reads cannot inflate this map. Admission input_pins must equal this exact derived map, whose entries must all occur in the broader concrete runner map.

V2 recomputes admission terminal file_count and files_sha256 from the exact map. The digest encoding is the pinned Snapshot.finish json.dumps(sort_keys=True,separators=(',', ':')) encoding. It requires zero tree_count and SHA256(canonical {}) for the guard's unused tree inventory. The actual auditor still requires positive tree_count. Path identity preimages and original auditor full snapshot preimages remain provenance-bound source outputs, not reconstructed by this pure checker.

Input capsule and exact29-key root disposition interfaces remain unchanged. The validator result schema is hol_remaining100_completed_audit_post_validation_result_v2. All actual references remain null. Only fictional component and AST tests ran; no actual input closure, capture, validator main, guard, auditor, resource or process observation ran.
