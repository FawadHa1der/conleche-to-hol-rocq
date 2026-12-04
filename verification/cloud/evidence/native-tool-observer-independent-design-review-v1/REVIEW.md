# Independent observer-interface V1 design review

Disposition: **changes required; V1 design is not cleared**. This is a review
of frozen repository source and metadata, not an observer implementation or
execution review. The V1 document, JSON and 58-file evidence manifest match the
three requested SHA-256 identities. The metadata check verifies 54 source
snapshots, all 96 definition anchors, 17 repository pins, two saved inventory
metadata files, and exact 16/34 nonlocal-name lists. Its retained input hashes
are unchanged after checking. It follows no embedded installation/build path.

## Blocking finding OBS-V1-01

The lane-B closed environment schema cannot express the promised complete
forwarding comparison. `EnvProjection.assignments.exact_selected_linux_name_order`
includes these four source-emitted assignments, but
`Environment.exact_names_order` omits all four:

- `LAKE_CACHE_KEY`
- `LAKE_CACHE_ARTIFACT_ENDPOINT`
- `LAKE_CACHE_REVISION_ENDPOINT`
- `LAKE_CACHE_SERVICE`

Lane B has no additional fields. Its report therefore cannot distinguish each
variable being unset from being set, although V1 Markdown lines 129–136 require
comparison against retained A `Env.vars` with exact unset-versus-set semantics.
Both pinned `Lake/Config/Env.lean` snapshots emit these variables at lines
297–300. The metadata check records four synthetic pairs of distinct maps with
identical closed B projections. These are schema counterexamples, not native
observations or evidence that a live malicious environment was accepted.

Rejection of ambient overrides and source derivation of expected absence are
valuable controls, but do not turn an omitted child field into a child
observation. Preserve frozen V1 and publish a separately reviewed correction
that includes all four names in the exact observed list and explicitly requires
their expected `null`/absence under the selected outer map, or narrows the
observation claim and supplies a separate authenticated absence mechanism.
The full forwarding-observation claim must not be accepted using the current
closed schema. This is a design blocker independent of the still-open execution
prerequisites.

## Source-level conclusions

The pinned sources support the proposed primitive getter APIs. Runtime values
remain opaque: githash, version, stage-0 and LLVM capability use native getters;
platform wrappers likewise do not prove an observed target. `versionStringCore`
is the numeric triplet, distinct from special-description/toolchain captions.
The compiler FFI wrappers preserve ordered arrays and apply source-defined
include/library prefixes and ROOT replacement. Manual Dynlib field serialization
is necessary because the generic ToJson instance preserves only its path.

The collocated, no-Elan A branch is consistent with `findLakeLeanJointHome?`,
`findInstall?`, `LeanInstall.get` and `LakeInstall.ofLean`. Bundled clang and
llvm-ar are conditional on actual existence; the design correctly refuses
fallback and leaves actual byte identity unestablished. `Env.compute` is an
`EIO String` computation, so the unimplemented probe must handle that API without
changing its semantics. A's ordered Env/FFI projections are source-based.

The B argv uses `--dir`, `--file` and `--no-cache` options understood by the
selected CLI source. `mkLoadConfig` resolves the root and constructs config
paths; `configFileExists` uses the explicit `.toml` extension directly. At
`Lake.CLI.Main`'s env action, an absent config selects `config.lakeEnv.vars`
without loading a workspace. `IO.Process.StdioConfig` defaults to inherited
standard streams, supporting the proposed supervisor-owned ACK transport.
Concrete path values, CLI startup initialization and absence of output writes
under `lean --run` remain declared open gates; this review has not executed them.
Avoiding a second Env.compute in B is correct because the forwarded search
paths would otherwise be prepended again.

Search resolution correctly distinguishes first root selection from existence
of the deeper module file. The 4.35 source implements root selection inline;
4.37 factors it into `findRootWithExt` and caches roots for `findOLean`. Neither
change permits falling through to a later root after a deeper file is absent.
The fixed nonlocal query lists match the frozen source projection, but are not
the complete set of modules dynamically imported. Source-defined module/IR
companion loading and later workspace augmented paths remain distinct from the
project-free query. Complete installation authentication and absence of earlier
workspace Init/Lean/Std shadowing are correctly retained as separate conditions.

## Preserved acceptance boundaries

The JSON typing, bounded strict parse, single object plus LF, raw-byte retention,
and flush-before-ACK requirements are coherent design requirements. No parser
or probe implementation was supplied or exercised, so this review does not
claim their implementation correctness. ACK remains transport sequencing only.

B's Lean child cannot directly supply Lake's own capability, version or target.
The design explicitly keeps the Lake/Lean provider equivalence boundary open.
Mapped-library names, matching reports and a `loader_ok` Boolean cannot close
it. Exact installed bytes, ELF interpreter/dependencies/search inputs and
symbol/version/relocation provider reasoning or a separately reviewed bounded
observation method remain necessary. Source snapshots and saved inventory
hashes do not establish current installed identities or runtime linkage.

The worker-PGID, parent/start-tick, direct-reap and observed-survivor rules are
consistent with the frozen worker design. This review makes no process-state
observations and does not reinterpret sampled evidence as complete isolation.
Exclusive control ownership, unchanged filesystem membership/identities,
callback-before-final-closure sequencing and retained validated anchors are
appropriate design obligations. Persistent before/after checks are not an atomic
filesystem snapshot.

Both successful native default audits and an actual V2 stage audit are required
before any observer output creation. Parent reports actual ConAgua failed at
two pinned upstream Challenge `sorry`s. That report was not independently
re-read here; it leaves the prerequisite unmet and gives no permission to bypass
it. The prior 2 GiB/300 s proposal remains unapproved. Exact probe bodies,
complete private environment, native provider method, current defaults/stage,
resource plan and launch review are all still open.

No actual observer, installed binary, `/proc` state or native output was read or
executed by this review. No proof job, lock, child agent or commit was started.
No frozen V1 input was edited. Actual observation, implementation/execution
authorization, resource approval, runtime/proof acceptance, compiler/ISA
correspondence and `full_port_complete` all remain false.
