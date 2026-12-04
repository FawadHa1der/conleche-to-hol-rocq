The committed `projection-attempt-v1.json.gz` contains the complete source-only
projection report. Its uncompressed SHA256 is
`2cc11faef5a37caba9b0bbc4c32c8d41be451c451f0dd9cc3348334a76131559`.
The 34,143,534-byte local JSON is an ignored duplicate, preserved in this Cloud
workspace. To restore that exact path in a new checkout, run `gzip -dk
projection-attempt-v1.json.gz` from this directory; gzip refuses an existing
destination by default.

The result manifest, independent review and root review bind the compressed and
uncompressed bytes. Source coverage is 560/442 modules with hypothetical setup
paths. This evidence does not accept actual setup/trace metadata, helper builds,
native correspondence, or the full port.
