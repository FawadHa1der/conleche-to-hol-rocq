This increment implements guarded **source staging only** for the separately
reviewed helper isolation plan. No concrete launch plan has been supplied, and
no checkout, clone, actual audit replay, compiler, generator or shared lock was
used to prepare it. Con-agua's completed actual default audit remains required.

The new files are independent of all frozen default-build and fixture code:

- `native_helper_stage_contract_v1.py` binds exact old controls, source and tool
  evidence; defines fresh paths, parent/request contracts, local acquisition,
  new source checks and explicit helper root resolution.
- `prepare_native_helper_stage_v1.py` is a read-only preflight. It replays both
  actual default audits and returns a proposed runner argv, without writing a
  plan, staging directory, receipt or dispatcher state.
- `stage_native_helpers_v1.py` is a proposed direct child of unchanged
  `linux_job.py`. Its future first staging write follows both default audits,
  exact input and parent-lock checks, and source/tool verification.
- `review_native_helper_stage_v1.py` independently validates a completed staging
  receipt, raw request/resource evidence, acquisition logs, fresh sources and
  private Git storage. It replays both original default audits read-only.

The proposal puts one source-acquisition transaction under a 2 GiB RSS cap,
1,800 second timeout and 7 GiB live reserve. These caps are **unapproved** until
root reviews a concrete hash-bound plan and schedules it. This does not change
the later requirement that each helper build and freshness command have its own
runner receipt and an explicitly audited inventory transition.

There are nine recorded acquisition commands: clone, detached checkout and
origin-metadata setting for each of con-leche, con-agua and Kraken. Additional
read-only Git probes occur during source checks and the default audit replays;
they are not disguised as acquisition commands. No Lean or C tool is invoked.

The future clone uses local Git transport with `--no-local --no-hardlinks
--no-checkout --no-tags --template=`. The acquired commit and every source byte
must match the frozen upstream inventories. An official origin URL is set only
as metadata: the record explicitly calls acquisition local. New Git directories
must be real and independent, with no common-dir, alternates, symlinks or
hardlinked files. A shallow history can be inherited and is recorded honestly;
complete Git history is not claimed or needed for exact source-tree identity.
The system Git binaries, helper aliases and shell are explicitly bound. Child
environment forbids network transports, global config, inherited overrides,
templates, filesystem monitors and pack hooks.

The worker records new source inode/stat metadata and full Git inventories.
Con-leche starts with no `.lake`; con-agua's only initial `.lake` subtree is its
fresh Kraken source clone, with no Kraken `.lake`. Each project has a new real,
empty `_tmp`. There are zero inherited project build artifacts. Exact manifests,
all source paths, both selected full Lean distributions and unchanged accepted
default audit chains are checked again after acquisition.

Helper roots are described, not built. The new resolver expands the real
`ConLecheTests` library declaration and resolves con-agua's explicit eight module
roots and four executable roots. It does not change `defaultTargets`, mutate
the old worker's globals or claim a complete dependency closure without a build.
`ConRon.Dump.Pins` retains its `vendor/con-ron` source ownership.

Git can spawn legitimate pack helpers. The source-staging child remains in the
runner's owned group. The worker holds the direct Git child unreaped after
`WEXITED | WNOWAIT` and rejects remaining visible descendants/group members,
including zombies, before and after reaping. The runner independently enforces
process-group/resource policy. This is visible-process evidence, not a hard
kernel no-fork guarantee. On a runner stop, preserve the entire failed attempt
and staging root; never reinterpret a partial `started.json` as completion.

Completed staging audit binds the canonical externally selected receipt,
exact raw request, output maps, source report and original log descriptors. It
recomputes visible memory headroom and sampled RSS, checks all visible OOM
counters, exact process identities and final reserve, and rejects stop/cleanup
contradictions or primitive-type substitutions. It parses each evidence buffer
against its own recorded hash. Both the initial record and final source record
are hash-bound from the completed stage record.

The source-stage auditor deliberately requires a **currently fresh** tree.
After helpers create `.lake` output, it cannot be replayed unchanged. The next
worker must authenticate this stage immediately before its first write, retain
the accepted staging report/receipt/source/log hashes as historical provenance,
and define its explicit source/tool/output transition. It must not describe an
old fresh-stage report as a still-current immutable-tree acceptance. The final
helper/generation freeze remains after all such authorized transitions.

The synthetic suite blocks real Popen/run/check_output, fork/signals/waits,
locks, proc scans, default-audit replays and full distribution scans. It uses a
fresh synthetic metadata map per validation and does not hash the compressed
distribution inventory containers. Small pinned project configs/source maps are
read to check actual root ownership. Tests exercise injected fake processes only.
Earlier provisional local test passes hashed the small compressed inventory
metadata containers; they never scanned installed distribution libraries.

This freeze is source-reviewed preparation. It contains no actual execution
acceptance, no helper-build dispatcher and no compiler/ISA correspondence claim.
`full_port_complete` remains false.
