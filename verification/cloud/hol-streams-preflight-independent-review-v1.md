# Independent camlp-streams preflight correction review

Approved the narrow preflight correction at the exact driver hashes recorded in `evidence/hol-independent-review/streams-preflight-review-v1.json`. The original failed preflight remains preserved. No proof statement, source pin, compiler recipe, audit condition, or resource policy changes.

The real camlp-streams META omits a version, so findlib reports `[unspecified]`. The corrected driver preserves that observation and requires exactly `camlp-streams.5.0.1` in the selected opam switch's installed package list. A root request alone cannot satisfy this requirement. Package, metadata, and artifact paths must resolve inside that same prefix, required artifacts must exist, and all metadata/artifact hashes are retained. Foundation composition rechecks the exact installation record; the shared core inventory includes the four opam metadata files.

Independently ran all 35 HOL synthetic tests successfully, including wrong/malformed/duplicate package entries, missing metadata, root-only package requests, conflicting findlib versions, external symlink escapes, and changed artifact detection. A read-only check of the actual selected installation verified its four metadata files and nineteen artifact entries. No compiler, kernel, or HOL execution ran in this review, and no proof acceptance is claimed.
