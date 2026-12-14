# Preserved inspection failures

Before the held source review was run, three read-only path inspections stopped on incorrectly assumed metadata filenames. No canonical or held output was written by those inspections, and no operational source was imported or executed.

- `db198b` (exit 1): after successfully inventorying the 900 canonical paths (31,172,420 bytes; no unexpected types), the inspection looked for `persistent-string-promotion-v13-g7-coherent-route-root-v1/source-generation.json`. The actual record supplied by its author is `generation.json`.
- `6f6a19` (exit 1): authenticated and printed the actual generation and concrete review, then looked for `concrete-independent-v1/manifest.json`. The actual filename is `source-manifest.json`. The complete available tool return is retained separately.
- `40f4ea` (exit 2): the `rg --files` inventory correctly listed the concrete packet, but a subsequent read in the same command used `source-freeze.json`. The actual filename is `freeze.json`. The complete available tool return is retained separately.

The corrected finite read `d12322` authenticated `source-manifest.json` (`48a86889...`) and `freeze.json` (`175335da...`). These filename errors did not alter any source, reader predicate, review scope, or authority record.
