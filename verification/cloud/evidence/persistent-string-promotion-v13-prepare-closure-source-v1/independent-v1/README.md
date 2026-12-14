# Archive helper closure scope

This source-only scan covers the explicit reads inside MAT8
`preserved_archive_job`, `portable_decoder_job`, and their selected admission,
history, terminal, report and byte-representation helpers. It finds 209 distinct
physical path/hash requirements, all already identical in failed binding
`7c89eb72...`. There are no additions or conflicts within this scope.

The decoder's 20-entry recipe map is checked against the exact policy authority
and canonical map digest. Its successful HOL whole is recorded separately as a
logical provider obligation. The remaining 19 entries and the three selected
parts remain physical. No whole archive is added to the physical map.

Only maps explicitly replayed with `memory.map`, plus explicit direct reads and
the decoder's exact physical map complements, are selected. The preservation
recipe's large input map is compared with the receipt as metadata; these helper
functions do not open its individual members. No generic nested JSON closure is
inferred.

The scan reads 23 fixed source/metadata files, including the two exact historical
receipt JSON records. It never reads archive/part contents, native proof
artifacts or other selected proof payloads, and never stats the selected map.
The report's `selected_payload_contents_read=false` excludes those explicit
source/metadata reads, which are listed in `checked_source_metadata`.

This is not complete MAT.prepare closure, current identity acceptance, a provider
execution, archive decoding, a new selection, or proof acceptance. The separate
current-recipe, predecessor and helper-bundle audits remain necessary.
