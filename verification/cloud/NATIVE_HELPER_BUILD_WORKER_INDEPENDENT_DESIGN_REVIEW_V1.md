# Independent helper-build worker design review

The frozen design is coherent within its stated design-only scope. No missing
design-level acceptance gate or blocking contradiction was found. This does
not clear a worker implementation, observer, registry adapter, historical
verifier, runtime auditor, resource envelope or launch. All actual bindings
remain null; runtime/proof acceptance and `full_port_complete` remain false.

The reviewed document is SHA
`ceff7a7c6ea33db62c837dc2bc78423d385ab58dafc3fcbe2ea64fc2b57c4242`,
its companion record is SHA
`561c369d9c4e6aa46448d769c934566678dafb3ed031178febd74bb8aa342d43`,
and its freeze is SHA
`f2dc4281a82055eac92498b0b0d98bb5d7b1c2a5cc031a9f7b3da0e8c27695b2`.
The independent check verified all 56 repository input pins, both archived
candidate copies, and 63 total retained repository files before and after.
Only repository sources and saved metadata were read. Paths embedded in saved
tool/default/staging evidence were not followed. No capability, actual path,
registry or current artifact observation was created.

## Scope and dependency boundaries

The workload is exactly one standalone library, eight nightly module targets
and four nightly executable targets. Ordered S1–S4 argv templates agree with
the frozen transition plan. The separately stored target identity list is an
inventory; its ordering does not replace those command target lists. Saved
source inventories bind every target. Building ConLecheTests is distinct from
running its shell battery, and building four executable files supplies no
fixture, generator or executable-run result.

The saved projection was read back, decompressed and hash-checked, without
rerunning its source calculator or creating an artifact registry. Its 1,002
saved setup rows match the context ledger and saved source inventories: 560
standalone and 442 nightly, including 425 ConAgua/vendor and 17 Kraken contexts.
Every saved setup uses the module system; there are 60,737 and 27,381 importArts
entries. The context roles contain zero standalone and 270 nightly object
roles, with no selected KrakenTactics/plugin/shared/deferred branch. These
counts authenticate the saved calculation, not runtime setup equivalence,
producer output counts, scheduling order, capability or nonlocal resolution.
The 16/34 nonlocal import names remain unresolved installation/search-path
obligations. The design preserves this distinction.

Core V2 and semantics V3 require source-owned bytes and singleton contexts.
Their source path spelling retains root FilePath dot joins while dependency
materialization uses the selected realpath layout. The design correctly
requires actual-root/cwd/materialization facts independently of emitted
metadata; substituting paths into historical hypothetical JSON is insufficient.
The selected package/context names, including stage `Kraken` versus catalog
`kraken`, have an explicit mapping. Observed trace names cannot choose context.

## Acceptance gates retained

1. **Actual prerequisites and history.** Both completed default chains and a
   completed independently audited fresh S0 stage are required. Before S1,
   the current fresh-stage replay is meaningful. After S1, S0 is historical;
   a new verifier must authenticate the retained chain while the live complete
   predecessor equals the immediately prior accepted post-inventory. S3 uses
   S2, retaining the still-fresh nightly checkout. The missing-before-sidecar
   exception in pure artifact V2 cannot excuse a change to an accepted S1/S3
   predecessor. Defaults, staging controls, prior receipts and audit versions
   retain their separate identities.

2. **Independent selected-tool facts.** Detected full Lean githash, exact
   versionStringCore, target and primitive LLVM capability must come from a
   separately reviewed observation using the exact selected installation.
   Trace captions and distribution labels are not observation authorities.
   A workspace shares one installation capability; the two installations need
   not agree. Compiler/linker/archive selection, headers, libraries, search
   paths and ordered untraced flags remain separately authenticated. Whole
   prefix identity includes internal symlink targets; loader/system-library
   and nonlocal Lean resolution boundaries are expressly additional work.
   Historical native smoke evidence supplies no current observation.

3. **Every producer and facet.** The future adapter must derive the finite
   registry from source/configuration and independently observed capability.
   Complete module setup, trace tree, independently reconstructed depHash,
   descriptor and actual owned output bytes are required. Object and four
   executable traces are also required, with source-defined root-first object
   dependencies. Both conditional BC shapes remain pending observation; the
   selected default C object facet is `.c.o.export`, including the Linux
   no-export alias. No `.bc.o`, `.c.o.noexport`, archive, plugin/shared or
   deferred family may be admitted by observing an unexpected suffix.

4. **Complementary pure validators.** Artifact V2 provides finite paths,
   descriptors and transition checks but explicitly does not provide setup,
   recomputed depHash or warning acceptance. Semantics V3 checks exact typed
   setup, ordered traces and byte-derived descriptors but does not provide
   inventory completeness, process evidence, warnings or producer provenance.
   The design requires both layers plus independent external gates. It does
   not elevate either layer's successful return into whole-build acceptance.
   Strict JSON, primitive types, optional-key presence, ordered arrays, duplicate
   Init imports, nonModule capture, clear-without-hash-loss and exact captions
   remain required. Output hashes without their producer checks are insufficient.

5. **Warnings, output inventory and freshness.** Every selected trace and raw
   log is inspected, including standalone, vendors, ConRon and Kraken beyond
   the wrapper's narrow namespaces. Errors/admissions fail; other warnings need
   independent disposition. Only exact trace-derived warning-store files and
   the reviewed zero-byte ConAgua script lock are special cases. The lock is
   not passed as a nonempty compiler artifact to semantics V3. Unknown files,
   archives, config caches, nested suffixes, `.nobuild` and temporary leftovers
   fail. Freshness permits only the exact sidecar/lock metadata changes, with
   source-derived ancestor directory changes; accepted compiled/setup/trace/
   warning bytes and identities stay fixed. There is no rebuild or repair
   fallback.

6. **Owned capture, archive and terminal closure.** Exact plans and helper
   buffers are retained before parsing/execution, and helper code is loaded
   from those same buffers. Complete inventories include empty directories,
   source/Git/control trees, defaults, tools and aliases. Checked descriptors,
   real ancestry, regular singly linked project files and unchanged read-time
   identities are explicit requirements. Every provenance callback precedes
   the final filesystem-only closure; returned anchors are the retained
   validated ones. Bounded batches must consume owned byte buffers from the
   same retained post-state and preserve complete facet coverage. Hash-only,
   lazy expected-value or unchecked reread substitutions are rejected.
   Historical bytes must be archived before later authorized mutation; no
   historical inode/mtime facts may be fabricated. The design correctly makes
   no atomic-global-snapshot claim.

7. **Execution and resource boundary.** The unchanged runner alone owns the
   shared serial lock. Each command and expensive audit gets its own reviewed
   slot; no nested runner, automatic retry, artifact/cache recovery or package
   update is allowed. Private HOME/XDG/cache directories retain identity and
   emptiness; TMP returns empty. Controls and evidence stay outside accepted
   immutable stage/default control areas. Legitimate compiler descendants are
   allowed during a build, while observed/adopted/escaped survivors, unexpected
   group members, nonzero exit, timeout, resource stop and cleanup failure block
   acceptance. Sampling is not represented as OS isolation or an allocation
   reservation. The proposed 2/16/8/8 GiB profiles, seven-GiB reserve and stated
   timeouts are not approved or empirically justified; payload/archive sizes,
   replay cost and current memory/disk admission remain launch gates.

## One implementation-facing clarification

Document line 147 says the native child remains in the “runner's process
group.” The exact pinned source requirement is the **runner-monitored worker
job group**. `linux_job.py` lines 239–243 start its worker with
`start_new_session=True` and require PGID equal to worker PID.
`native_followon_runtime_v1.py` requires that worker identity and checks a
direct native child's PGID against `worker['pid']`. The native child and its
compiler descendants must inherit that group; they must not join the runner
process's own OS PGID or create a new session. The runner remains the separate
parent and shared-lock owner.

This is a wording clarification within the already open exact process-evidence
interface, not evidence that a new worker is implemented or a missing cleanup
gate. The future concrete protocol and adversarial tests must bind the exact
PID/start/parent/job-PGID equations. This review changes no frozen design byte.

## Work still required

The design explicitly leaves eight implementation/launch gates open: the exact
getter/serialization and external-dependency observation; actual path adapter;
historical-chain verifier; capability-sensitive registry/context/semantic
adapter; bounded archives and disk admission; exact process and untraced command
configuration protocol; separately pinned worker/coordinator/auditor schemas
and adversarial fixtures; and completed actual prerequisites plus concrete
resource/launch review. None was discharged here. No extra missing design-level
requirement was inferred merely because those implementation details are open.

S4 would remain a helper-build integrity checkpoint. Generation at those paths
needs later authorized transitions, and no fixture result, assembly regeneration,
compiler/ABI/encoding/ISA/loader refinement, x64 correspondence or final port
audit follows from this design or the saved pure projection.
