# Independent retry failure verifier source review

Selected candidate: ../validate_failure.draft01.py, SHA256 bcf49db17956143b672eda352d2d815aaaa9349f9c944989bad22ec96b1296ee (24701 bytes).

The independent source and fictional-helper review passed 110 checks, including 67 expected semantic rejections. Thirteen historical function bodies, including validate_metadata and the one-predicate full11 failure helper adaptation, remain byte-identical. The identity and bounded read_fixed functions are copied byte-for-byte from the reviewed recollection adapter. Only historical validate_documents/main are changed, plus the intended identity/read_fixed/validate_recollection additions.

The exact INPUTS contract enumerates 34 distinct metadata files totaling 41,697,320 bytes. Its largest leaf is 16,337,399 bytes, within the existing 16 MiB leaf cap; aggregate remains below 128 MiB. The source records KeyError/source_root at the specific V13 G7 template call chain, preserves the full first-pass census, and checks that the previously missing freeze is now selected. It explicitly records output_absence_checked=false and no current physical identity, payload reread, preparation or proof acceptance.

The new provenance function was tested only on an explicitly fictional, unissued in-memory fixture. Mutations covered retained poll/collection conservation, original/new descriptor joins, fresh construction chronology, review/receipt identity and authority flags. The fixture is not a positive complete actual full11 or failure-validation fixture. Actual full validation, actual metadata readers, actual clocks, providers, consumers, selected payloads and absence observations were not invoked.

review.json is the original actual test report. review-final.json adds the parent's requested explicit source-review schema fields and exact source/config descriptors without changing the results or rerunning the tests. All reports and exact tool returns are retained. Source review is not runtime or proof authority. Root alone may perform the separately authorized metadata-only actual invocation after sealing.

manifest.json excludes itself, freeze.json and the later sealing return to avoid self-reference. full_port_complete=false.

