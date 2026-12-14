# Independent retry issuer source review

Selected source: `../issuer-retarget-source-v1/build.draft04.py`, SHA256 `cf9b46195fd699132167ab21993495e76c45e9a2b27d764c86ab991968a22fc6`.

Selected generic review: `review-v2.json`, 109 checks including 72 rejection cases. Selected actual metadata resolution: `actual-resolution-review-v2.json`, 16 checks against root review `be96850c…` and independent review `71263820…`. Both return the unchanged issuer bytes `5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b`, 3,546 bytes. No issuer was imported or executed.

The independent byte reconstruction verifies six literal substitutions against the pinned v9 baseline, unchanged `read`/`save` helpers and all other source bytes, and the adapter's sole PROPOSAL assignment change. Resource floors remain 11 GiB available RAM and 4 GiB free disk. Pending metadata reads remain exactly 22; resolving actual reviews adds only root and peer, for 24. Runtime source pins remain exactly ten. The two binding/history inputs remain separate and unread here.

Two findings and their corrections are preserved. Draft02 accepted fictional peer records aliasing the separately declared binding/history paths with conflicting hashes; `probe02.json` records both in-memory reproductions. Draft03 added exclusions and passed fictional tests, but actual resolution failed because the actual peer uses `checked_files`, not the historical `proposed_runtime_checked_files`. The exact failure return is retained. Draft04 explicitly requires the current root/peer schemas, current map names, peer source/generation/command joins, and both direct-data maps. There is no fallback accepting the old map field.

`review.json` and `test03.py` document the superseded draft03 generic review; they do not claim actual resolution success. `resolve_actual.py` and its failure are also superseded. All fictional positive records existed only in memory. Actual root metadata was read without modification.

The issuer is parsed only. No request, runtime command, source launch placement, selected payload read/stat, provider, consumer or proof execution occurred. Full terminal/poll retention remains required; the future direct-directory inequality `6 + q + a <= 32` is a necessary condition, not current admission. Runtime acceptance and final proof audits remain outstanding. `full_port_complete=false`.
