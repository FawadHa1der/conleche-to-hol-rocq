# Failed Main closed-prefix design: required clarifications

This separate, source-only addendum resolves the three blocking clarifications
in `rocq-failed-main-closed-prefix-independent-design-review-v1.json`
(`fa23373103586598276208348bf6d8e4b1f80681580318b8fe210cd69e21bc9f`).
It takes precedence over the corresponding ambiguous passages in the original
design, whose Markdown `432090a1…` and JSON `a6f03b08…` remain unchanged.
It supplies no producer, auditor, preparation, tests, certificate or execution.
All acceptance, origin-usability and full-port-completion flags remain false.

## Exact environment for the three new proof-tool commands

The frozen `linux_job.py` (`d6b55ade…`) has no environment argument or recorded
environment field. Its `run` function hashes command inputs and the resolved
first executable, writes its request, and calls `subprocess.Popen` without
`env=`, with a new process session and the given working directory. Thus the
child inherits the producer process's effective environment. A manifest merely
listed as an input would not establish that the producer applied it.

Preserve that runner byte-for-byte. The separately reviewed producer must use
the following concrete enforcement and evidence path; no shell wrapper,
`subprocess` monkeypatch or edited runner is needed.

1. Prepare one immutable `runtime-environment.json`, with a distinct
   `rocq_failed_main_prefix_environment_v1` schema. It records the selected
   canonical prefix/build, the **complete** allowed child environment map,
   exact lexical and resolved tool paths/hashes, any supported interpreter
   chain, and the producer/runner/helper hashes. The reviewed request and
   preflight bind its SHA256; the manifest does not recursively hash those
   records. It is part of every new command's exact input map and all final
   observers. No environment record is fabricated for historical commands.
2. The six runtime variables must equal frozen `rocq_extend.runtime_paths`
   and the anchored historical identity's runtime map, without ambient suffixes:

   | Variable | Exact selected-prefix value |
   | --- | --- |
   | `COQLIB` | `<prefix>/lib/coq` |
   | `ROCQLIB` | `<prefix>/lib/coq` |
   | `ROCQRUNTIMELIB` | `<prefix>/lib/rocq-runtime` |
   | `OCAMLLIB` | `<prefix>/lib/ocaml` |
   | `OCAMLPATH` | `<prefix>/lib` |
   | `CAML_LD_LIBRARY_PATH` | `<prefix>/lib/stublibs` |

   Add only `PATH=<prefix>/bin`, `LANG=C`, `LC_ALL=C`, `TZ=UTC`, and fresh
   build-local `HOME=<build>/runtime-home` and `TMPDIR=<build>/runtime-tmp`.
   HOME starts empty, so ambient user configuration is not imported. These
   private directories are separate from sources and proof objects; define
   and inventory their permitted scratch effects in the implementation.
   There is no inherited PATH tail, empty PATH component or working-directory
   search. Reject prefixes/build paths that cannot be represented unambiguously
   in these path-list values. No other environment entry is allowed.
3. Before any new tool command, reject active nonempty `COQPATH`, `ROCQPATH`,
   `OCAMLPARAM`, `OCAMLRUNPARAM`, dynamic-loader `LD_*`/`DYLD_*` overrides and
   `GLIBC_TUNABLES`. Empty unsupported entries are removed. Other ambient
   entries, including Python/OCaml/Rocq configuration not in the exact map,
   are not copied. Do not publish secret ambient values. Replace, rather than
   update, `os.environ` with the complete manifest map. The producer runs in a
   dedicated single-thread process; it must not provide callbacks, signal
   handlers or concurrent workers that can mutate the environment during a
   runner call. Its approved literal launch also binds the producer's Python
   executable and uses isolated Python import behavior with only the pinned
   helper location explicitly enabled. Active loader overrides must be absent
   from that launch environment as well.
4. Pass absolute selected `coqdep` or `coqchk` paths to the unchanged runner.
   Bind their lexical-to-canonical aliases and bytes before and after each
   call. Resolve any shebang/interpreter chain during future preparation,
   without executing it; accept only explicitly supported, hash-pinned
   interpreters and exact lookup under the controlled PATH. Unknown shell
   launchers, interpreter switches or external fallback dependencies refuse
   pending a separately reviewed rule. This addendum does not assume the
   current binaries' format or inspect the current prefix. Full prefix
   membership/bytes and supported-topology checks still apply.
5. Before each runner call, verify exact equality of the live `os.environ`
   mapping and manifest, the frozen producer/runner/helpers, tool identity,
   command, working directory and manifest hash. Write one exclusive immutable
   per-command environment-application record binding that equality claim,
   command ordinal/label, request/preflight/manifest anchors and exact argv.
   Pass this record, the manifest and frozen producer/runner as inputs to
   `linux_job.run`, together with the full command-specific proof/control map.
   Immediately after return, require the same exact environment and identities;
   otherwise preserve a failed result. Bind the corresponding receipt SHA and
   post-call check in a separate immutable application-result record. Repeat
   the complete environment comparison in the terminal guard.
6. The new independent auditor reconstructs the manifest from the anchored
   prefix/runtime and reviewed policy; checks exact allowed keys, values,
   executable/interpreter resolution and both application records; and binds
   them through each actual runner request, receipt, executable field and
   complete input map. It pins and source-reviews the producer enforcement and
   unchanged runner inheritance semantics. The producer's frozen code plus
   checked application records and receipt chain establish this control; the
   legacy receipt alone does **not** attest an OS-captured environment. Do not
   invent an `env` field in old or new raw runner receipts.

The environment manifest is checked before preparation seals its preflight,
before/after each command, and with all final source/object/control/raw-evidence
observers. Later implementation tests must cover an unapplied or altered map,
unsupported override, inherited PATH tail, wrong executable/interpreter,
missing application record, receipt with a different manifest input, and late
manifest/environment changes. No such tests run as part of this addendum.

## Both fresh dependency commands are mandatory

The future execute phase must run exactly these three new command roles, in
order, through the unchanged guarded runner:

1. Fresh subset `coqdep -sort -R . ConLeche <all 1713 staged .v files>`.
2. Fresh subset `coqdep -R . ConLeche <the same complete .v set>`.
3. Fresh recursive `coqchk -silent -o -R . ConLeche
   ConLeche.SourceParallelWorkerStopAvailability`.

Both dependency commands use 1 GiB / 120 seconds / 7 GiB reserve; both must
succeed and their actual sort and adjacency must exactly match the derived
closed subset before the kernel may start. They cannot be omitted, replaced
by old full-plan outputs, or treated as optional optimizations. The kernel
remains 16 GiB / 3,600 seconds / 7 GiB reserve, needs measured 23 GiB admission,
and must recursively cover the entire 1,713-module closure with all four unsafe
categories empty. Its frontier is independently derived, not trusted from a
count. All three commands use the same effective-environment manifest and
strict input/receipt links above. No compiler runs in this new generation.

## Historical source inputs and the repaired working tree

The archived path-class analysis is
`evidence/failed-main-prefix-design-independent-review-v1/archived-input-path-classes.json`
(`66eea036b33f082cb5e5f2071898a33c29b42c2e5233a72c369df9077be99333`).
Its 1,447 actual receipt maps contain **zero repository working-tree `.v`
inputs**. The two coqdep commands bind 1,722 staged `.v` sources plus 16 controls.
The 1,445 compiler attempts bind one staged source, actual staged prerequisite
objects, and the same 16 controls. This is archived path classification, not a
substitute for the future verifier's complete receipt validation.

The five generation controls are `identity.json`, `request.json`,
`source-plan.json`, `source-pins.json`, and `origin-index.json`. The eleven
external controls are the old full plan and complete pins, partial269 result
and preflight, and the seven frozen scripts (`linux_job.py`,
`rocq_dependencies.py`, `rocq_extend.py`, `rocq_extend_main_partial.py`,
`rocq_extend_partial_v3.py`, `rocq_fresh.py`, `rocq_partial.py`). All sixteen
remain checked at their **actual original receipt paths and hashes**.

The new failed-prefix verifier must therefore distinguish these path classes:

| Path class | Required interpretation |
| --- | --- |
| Canonical failed-generation staged `.v` files | Verify all 1,722 historical bytes against the full old plan/pins, unchanged canonical staged files and archived generation snapshot. Copy only the completed 1,713 subset into the new generation. |
| Original plan rows such as `rocq/SourceParallelWorkerQueueMutexAvailability.v` | Historical repository provenance labels, not current working-tree receipt inputs. Verify their archive-anchored historical repository bytes against old plan/pin and staged hashes; do not dereference the present working tree to require obsolete bytes. |
| Canonical generation/external controls and staged `.vo` inputs | Reconstruct exact historical request/receipt input maps at the recorded paths; require unchanged bytes and alias/identity bindings. Never rewrite paths to archive copies. |
| Original fresh generation and partial269 history | Use the unchanged strict 5172/0e recursive staged-source and provenance-record contract, preserving all canonical generations and metadata. No new origin format is accepted by these helpers. |
| Current repaired working-tree source | Keep the repair in place. It is outside these historical receipt inputs and outside the proposed certified subset. Any later compile/reuse plan must independently pin its new bytes and invalidate the affected closure. |

The archived QueueMutex source and old plan/pins have SHA256
`fb07e024922de49bbb5a14d7a76cb87bb44902ebb277e2e37d4b7b05915a53e4`.
Root's preserved source-repair review records the current replacement as
`a0cd01bf4a4a17b8cb6295ea0b54e0ad6cb5cf764c511c9fc7e44f239466f4da`.
The addendum does not inspect or alter that working-tree file. It does not
restore the old source, move the repair to another root, modify historical
plans/pins, or rewrite receipt paths. The old plan's provenance label remains
truthful because its bytes are preserved in the anchored archive and staged
generation. Missing canonical staged sources, objects or controls remain fatal;
this is not a generic relocation or archive-only reconstruction mechanism.

This supersedes the original design's suggestion that every repair must live
in a separate source root. It does not alter the success-only 573 auditor's
current-source checks, f8ec issuer, d739 consumer, or frozen 5172 semantics.
Those success-only paths are not invoked on this failed Main generation.
Historical full1722 provenance, both 269/1444 lineages, excluded nine-module
suffix, new whole1713 kernel, independent completed audit and later separately
reviewed consumer remain mandatory. No correspondence count changes.
