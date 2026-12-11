# Inert absence launch source setup V7

This generator derives issue-request.py and confirm-scan.py from the exact reviewed root-launch V6 sources. It changes only closed path, hash and session literals. Every helper definition remains byte-identical. The issuer's two helper definitions and the confirmer's four helper definitions retain their prior logic, including exclusive writes, exact command matching, synchronous null-session terminal collection and retained scan identity checks.

The required parameter object has exactly three fields: `root_source_review_sha256`, `actual_capture_acceptance_sha256`, and `prepared_result_sha256`. All are currently null. History is bound through the accepted preparation result; no separate unused history hash is invented. Real source output creation is refused until all three fields contain SHA256 strings. Root review remains pending even after rendering.

Fixed routes are collector source V6, root source review V6, disposition/absence output/root-launch V7, bindings V7, capture actual acceptance V7, and final absence actual terminal review V4. The capture acceptance contract is V9. No request issuer, confirmer, activation or scan is executed by source setup or its fictional tests.
