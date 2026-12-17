# Replay four installed graph kit statements after row 1128

The [driver](../../hol_knot_anyfuel.py) and [monitor](../../hol_anyfuel_exit.py)
are a separate branch of the [history replay](../hol-rows-1002-1128-v3/README.md).
Keep the split and joined catalogue schedules unchanged. This branch
adds zero catalogue rows. It selects the fitted graph kit expansion
and two [installed recursor drafts](../hol-anyfuel-installed-drafts-v1/README.md)
with four theorem candidates and no new definitions.

## Offline checks

The [six file hashes](overlay.sha256) match the installed files. From the
checkout root set `PYTHONPATH=verification/cloud` and use the pinned
Python with `-B`. Run `-m unittest -v test_hol_knot_anyfuel`, then
`verification/cloud/hol_knot_anyfuel.py` without arguments and
`verification/cloud/evidence/hol-anyfuel-1128-v1/model.py`.
The [12 tests](tests.log) include a synthetic proof trace, the original
history review check and rejection of altered terms, arrays and
registration order. The [quotation check](check-terms.log) regenerates
all four typed terms from ML quotations using the limited source
grammar and the [projected types](../hol-anyfuel-installed-drafts-v1/decoder-types.json.gz).
It compares the resulting fixture bytes and all four hashes after
normalization of bound variable names. This cannot establish a HOL proof.

## Pending execution

The [argument lists](commands.json) are proposals, generated from the
authenticated history arguments. The [preview](preview.json) describes
seven commands including the full predecessor initialization. Verify the
predecessor recipe with the prepare arguments before executing through
the monitor, in an idle proof window with adequate disk headroom.
Keep the original runtime budget and reserve. Reconstruct with
`--check` and independently verify input lineage, outputs, registry,
proof terms and the unchanged kernel state before any component credit.
The wider runtime provenance and source rule connections remain open.

`proof_acceptance=false`, `full_port_complete=false`.
