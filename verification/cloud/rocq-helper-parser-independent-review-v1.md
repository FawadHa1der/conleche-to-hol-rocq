# Independent dependency helper and source-plan review

Approved the narrow `rocq_dependencies.py` qualified-identifier fix and `rocq_fresh.py` helper-identity hardening at the hashes recorded in `evidence/rocq-helper-parser-independent-review-v1/review.json`. The driver SHA256 is `b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f`. Previous driver review, its exact saved source, and completed pilot evidence remain separate and unchanged.

The scanner now distinguishes a vernacular terminating period from the period inside `C.Load` or `SourceLiveCommands.Load`. It still rejects actual unsupported Load/Require directives and malformed comments/strings. This is a provisional source parser; authoritative coqdep adjacency/order checks remain mandatory before compilation.

The driver hashes its dependency-policy helper before and after import, includes that hash in build/result identities, and checks it before and after every executed command and before the terminal result. A changed helper refuses launch or refuses a success-shaped result. Existing build identities cannot silently resume under a changed helper. Thirty relevant tests passed: eight parser tests and twenty-two fresh-driver guards, including three helper-mutation cases.

Independently checked all 4,440 Main source hashes against the fixed historical checkpoint `e1dc5419c741e412f9c1c0631de22b3559946065bd3634b541bb48f346cdec7d`, the topological plan, and all 82,729 provisional local import edges. Its source-pin map contains 4,440 entries; 343 agree with existing conagua provenance and 4,097 are additional Main pins. Recomputed every stored import list from the current sources.

Also verified that the combined push/writer plan is exactly the union of the retained standalone plans: 879 modules, seven pending targets, and 584 shared entries with identical source hashes and import lists. Every source matches fixed accepted/pending provenance. These checks establish source identity and planned dependency structure only. No coqdep, compiler, or proof kernel ran during this review, and no accepted counts or full-port status change is authorized by these plans.
