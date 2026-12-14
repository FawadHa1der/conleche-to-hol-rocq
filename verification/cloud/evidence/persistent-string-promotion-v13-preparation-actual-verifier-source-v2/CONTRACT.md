# Pure retry metadata verifier

Selected source: `verifier.draft01.py`, SHA256 7026722e6c47ad1639bd3d84c267680e97f88fec19c237502f6a88addafa9a97. The fresh module retargets the frozen v1 draft02 (fd55952c) with exactly 54 AST literal substitutions. Every other source byte and AST field is conserved.

The retry uses attempt v11, source v10, launch v11, selection v11, actual binding 77419c40, census 15,721 / 1,879,160,269 bytes per pass, capture root be96850c and actual issuer root 20d0a340. Destination bindings v10, acceptance v8, materializer v8, history 13 jobs / 704 leaders / 68 controls, and all phase and metadata bounds remain unchanged. The current concrete peer's exact operational map is named checked_files; the single approved schema-key retarget uses that field explicitly without a fallback.

All 18 fixed source/metadata pins are authenticated, including both actual launch source copies. Five prior pins are unchanged; thirteen key/hash pairs are retargeted. The source-authoring program never executes the verifier or generated consumers. Independent tests may call only inert descriptor, parameter and metadata-domain helpers with fictional in-memory inputs.

`verify(parameters, metadata)` remains a pure API over supplied immutable bytes. Its closed parameters require six future artifact descriptors and four actual observed lengths. None is fabricated or recorded as an actual value here. Capture collections retain full eleven-field validation; acceptance remains closed twenty-four-field validation. The finite metadata domain, exact input maps, complete census, two journals and unchanged history checks remain in force. Zero through twenty-six capture polls produce acceptance domains of 27+q paths; this necessary bound does not replace the independent 32-child launch-directory limit.

The filesystem reader is not implemented. A separately reviewed reader must authenticate actual collection metadata, derive the finite domain, enforce source hashes, exact known larger-file lengths, regular single-link identity and before/open/after stability, and all byte/directory bounds before this API can be used for an actual review. This packet performs no such read, no actual full verification, no payload traversal, and no capture/provider/consumer execution.

Historical failures, plans and old source packets remain unchanged. This source review grants no execution, proof, gate, compiler or final-port authority. `full_port_complete` remains false.
