# Held preparation-confirmer and writer-post integration

`build_consumer(role, baseline, fragment, parameters, metadata, current_base_fragment=...)` is a pure source transform. It returns source bytes and a conservation record. It never reads a filesystem path, writes a candidate, or executes the generated consumer. All descriptors and path slots required for the selected role must be concrete. Source-generation fixtures use clearly fictional controls and cannot establish actual preparation or writer acceptance.

The exact source baselines are preparation confirmer `893755ba…` and writer post `33b6796d…`. The exact metadata fragment is `784a426b…`; the current-base fragment is `e55c532d…`. Baselines and fragments are digest-pinned before transformation. The frozen preceding contract is `E/persistent-string-promotion-v13-post-acceptance-integration-contract-v1/contract.json`, SHA `f1e9da29…`.

## Original preparation

The confirmer retains its four existing helper definitions byte for byte. All terminal collection, expected command, per-file metadata hashes, both complete journals, per-row identity/ancestor/byte-count comparisons, count/total checks, selected-history relations, false flags, chronology, and the exact 24-field actual-acceptance V2 output remain.

Exactly three metadata parses are strengthened. The existing inventory parse is bound directly to its fixed path and `outcome.files.inventory` SHA. The preparation-result and generated-history parses are likewise bound to their outcome descriptors. The same history byte string supplies the summary census. Earlier file-hash checks and original pretty-byte comparisons are retained. This is a source-level improvement for new census authority, not evidence of a mutation in any prior accepted run.

The result requires the exact 15-field V13 preparation shape. The closed history literals become thirteen jobs, twelve positive sessions, 704 leaders and 68 controls; the null-session job remains in the complete selected history. Original physical counts remain N/P. The new prepare-only summary is checked against precisely N original pins plus one generated-history pin, using the journal-validated inventory sizes and `len(history_raw)`. The actual acceptance continues to report N, P, and N+1 separately.

## Writer post

All existing writer-post definitions except `verify` and `current_base` remain byte-identical. `Metadata`, inventory/journal validation, every leaf/total/metadata cap, terminal protocol, gate construction, both 120-second checks, issuance time, source and origin equations remain unchanged.

`verify` validates the original prepare-only summary against the exact original binding-plus-history map M0, using its subset of the complete authenticated writer inventory. It validates the nested materialized summary in prepare+validate mode against the full writer map W. Only after both checks may the exact expected boundary include the validated summary. No summary field is dropped. Every other boundary field, the complete 14-field V8 materialized result, and the 26-field gate remain exact.

The current-base fragment binds the V13 migration and specializes only the selected `v10_current_plan` recipe-schema equality from V5 to V8, replacing the old V7 specialization. Producer, certificate, 577 reuse, 117 fresh and resource equations are unchanged. Non-preparation protocol schemas remain unchanged.

## Fixed summary and compact metadata

The helper loads only the fixed summary source `016d30d8…` and policy `de41922a…` through the caller's authenticated metadata reader, requires both to be physical pins, bounds each byte string by 16 MiB, checks both digests, and calls the public `validate_summary` API. It creates no provider, ownership instance, payload replay, fake full-buffer map, or summary-derived census. Pure tiny fixtures use explicitly fictional policies through the existing private summary algebra only in test namespaces; production uses the fixed public API.

The preexisting compact transforms apply only to capture/writer inventory and declared/checked maps, plus boundary physical-capture metadata. These consumers compare their parsed values; deterministic compact declared and checked maps remain byte equal. History, preparation result, gate, journals, outcomes and terminal bytes retain their original encodings. No global encoder changes here.

## Pending work and review boundary

`PARAMETERS.pending.json` contains no invented actual descriptor or physical census. Initial binding and selected-history hashes, N/P, concrete capture/writer templates and source clearances, acceptance contract paths, and later actual records remain pending. Final source that embeds a binding digest must not be inserted into that same initial binding. Generic source/summary controls enter first; generated sources and reviews enter later closure stages. Issuer, post-command, capsule and independent actual-acceptance adapters remain separately scoped follow-up consumers.

The nominal provider bound and all existing physical/metadata limits are unchanged. Summary namespace, policy parsing and per-path size maps add bounded metadata allocations; final physical closure and process memory feasibility still require root review. This packet does not prove them.

Author builder tests run both transforms only in memory. An initial test expectation incorrectly rejected the authorized current-recipe V7-to-V8 specialization; its test/source/observed failure are preserved under `attempt01`. The corrected suite passes 15 checks. Separate helper/census/mutation tests and current-base tests are frozen dependencies. Root-assigned independent integration review remains required before concrete source placement. No actual acceptance, scan, capture, preparation, materialization, archive or native payload operation has been performed by this packet.
