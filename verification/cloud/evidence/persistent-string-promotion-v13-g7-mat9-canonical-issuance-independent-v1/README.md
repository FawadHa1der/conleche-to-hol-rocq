# Canonical MAT9 issuance audit

Selected harness: `audit-v2.py` SHA256
`0e890687b7768d349113e2493ced1e8b8d0a5b95c92348dfa60540d7527274b6`.

The finite metadata audit passed 84 checks and 43 rejection cases, actual
`684c40`, exit 0. It authenticated the canonical peer `87f814af…` as an exact
byte copy of the sealed held record and canonical root `ad3dc387…` as exactly
peer28 plus its actual canonical peer pin. Source, schema, false authority
fields, UTC chronology, separate provenance, and actual issuance `d5e000`
arguments/stdout join the preserved generation and observation records.

The exact 53-entry preissuance metadata map is the union of 35 inherited source
observations and 18 additional audit inputs. The 18 additions were authenticated
and their lengths checked; the 35 inherited source observations remain linked
metadata, not a repeated leaf scan. The prior held69/17, concrete54 and map21
reviews were authenticated and reused without reexecution. The audit read 27
bounded source/metadata leaves in total, including the issuer as source text.
No operational module was imported or run; no provider, materializer, capture,
proof, selected payload, canonical write, or 28/900-leaf rescan occurred.

The original `audit.py` and failed actual return `e137dd` are preserved. That
harness assumed 26 generation fields; actual metadata and the already-correct
named domain both contain 25. The selected harness changes only that numeric
comparison. It does not change or weaken any named field or canonical record.

The two canonical review records are the active pins. Issuance evidence and
this finite packet are separate offline audit pins. The old 15,721 selection,
whole historical maps and combined901 obligations remain required. This audit
does not establish a new complete selection, preparation acceptance, phase fit,
runtime admission, or proof result. `full_port_complete=false`.

`seal-tool-return.json` is the trailing actual seal receipt outside the
self-hashing closure.
