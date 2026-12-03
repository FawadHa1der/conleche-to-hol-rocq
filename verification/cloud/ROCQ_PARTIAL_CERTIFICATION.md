# Separate certification of a compiled Linux Rocq subset

`rocq_partial.py` uses a new certificate format. It never invents a successful
`rocq_fresh.py` result for an interrupted or failed full plan. It does not change
the frozen fresh driver, process runner, dependency helper or approved extension
v2. Extension v2 continues to require its original fully audited origin format.

For the failed 879-module push/writer generation, read-only graph inspection
found 583 successful compiled markers, a dependency-closed subset, and five
maximal frontier targets:

- `AguaLArenaNameStringSlices`
- `AguaLFrontInputSlice`
- `AguaLFrontPoolFinish`
- `AguaLFrontStrPutAllocation`
- `AguaLFrontStringNameFrame`

These are proposed partial-audit targets, not a kernel result. In particular,
`AguaLFrontStringCoreGrowth` is excluded. Its failed source and original evidence
remain unchanged; a separately reviewed working-tree repair can be used in a
later new source plan.

The helper has three separate operations:

1. `prepare` validates the original reviewed identity SHA256, complete toolchain
   inventory, version receipts, immutable source provenance, all original staged
   sources and full-plan authoritative `coqdep` receipts. It checks each retained
   successful compiler receipt, source/object hash and prerequisite object. The
   retained marker set must be closed, its size must match an explicit requested
   count, and the computed frontier must cover exactly that set. It exclusively
   copies the subset sources/objects and all verified origin metadata/evidence
   into a fresh directory. No proof tool runs.
2. `execute` requires a separately reviewed preflight SHA256. It revalidates the
   entire origin, copies and evidence, then invokes the unchanged guarded runner
   for one new recursive `coqchk -silent -o -R . ConLeche` of every frontier
   target. All subset source/object pairs and generation controls are inputs.
   Afterward it revalidates the origin, exact toolchain, copied artifacts and
   evidence; verifies the actual child receipt; and requires all four unsafe
   assumption categories to be empty. Existing attempt evidence or a terminal
   result makes the operation nonresumable.
3. `verify` takes an explicit partial-result SHA256 and independently rebuilds
   the complete provenance, source/object, copied-evidence and kernel-receipt
   linkage. Only a genuinely successful new kernel certificate passes.

The original source paths recorded in its full plan are provenance descriptors.
The old staged sources are what the old compiler and `coqdep` receipts bind.
Changing the current working copy of an uncompiled failed target does not require
changing that old stage or its historical source pins. No new working-tree bytes
are substituted into the partial certificate.

The new schemas are explicit:

- `origin-info.json`: `rocq_verified_compiled_prefix_v1`, with the original full
  plan, anchored identity, exact successful compile records, subset plan and
  every verified metadata/artifact digest.
- `source-plan.json`: `rocq_partial_source_plan_v1`, containing exactly the
  closed subset and its complete frontier.
- `origin-index.json`: original absolute evidence path to preserved snapshot
  path and SHA256; all snapshots are checked against the original manifest.
- `copies/<module>.json`: byte-copy lineage to the old compiler receipt, original
  identity, source/object hashes and each prerequisite's original receipt/hash.
  `copy-manifest.json` binds every copy record.
- `preflight.json`: `rocq_partial_preflight_v1`, recording all metadata hashes,
  source counts, frontier, pinned helper/driver hashes and pending-kernel status.
- `partial-result.json`: `rocq_partial_certificate_v1`, binding the preflight,
  original identity, subset plan, copy manifest and new actual kernel receipt.
  A failed attempt retains a nonpassing result and its raw evidence.

Prepare uses exclusive writes, file and parent-directory fsync, and read-only
copies/records. The original build must remain intact. Unsigned records are
integrity evidence, not protection against an adversary replacing the entire
workspace and its trusted review.

An illustrative preparation command, after source review:

```sh
python3 verification/cloud/rocq_partial.py prepare \
  --origin-build /workspace/.proof-native/linux-push-writer-v1 \
  --origin-identity-sha256 REVIEWED_ORIGINAL_IDENTITY_SHA256 \
  --prefix "$OPAM_SWITCH_PREFIX" \
  --build /workspace/.proof-native/linux-push-writer-partial583-v1 \
  --expected-module-count 583
```

After the coordinator reviews its generated preflight and assigns the serial
compiler/kernel slot, the execution command is:

```sh
python3 verification/cloud/rocq_partial.py execute \
  --build /workspace/.proof-native/linux-push-writer-partial583-v1 \
  --preflight-sha256 REVIEWED_GENERATED_PREFLIGHT_SHA256 \
  --prefix "$OPAM_SWITCH_PREFIX"
```

These examples are not execution evidence. The default audit cap is 16 GiB with
a 7-GiB reserve; actual container headroom must admit the configured cap. Synthetic
tests use temporary fake objects and a mocked runner, with real process creation
and shared-lock access forbidden.

Every preparation, copy and result retains `proof_acceptance=false` and
`full_port_complete=false`. A later separately reviewed extension version may
consume only a partial certificate that passes the strict verifier. It must
still compile changed/new modules and recursively check its whole new target
closure. Partial certification accepts neither the failed writer theorem nor
any source/native/full-port correspondence.
