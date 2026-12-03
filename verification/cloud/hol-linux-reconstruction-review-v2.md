# HOL Linux reconstruction review

This review starts from `385e64f150e4ddb0a415c9cd060a5988fcdbda72`.
`full_port_complete=false`; the historical accepted HOL registry is 446,
and no Cloud project proof baseline is claimed by source recovery.

## Exact core source recovery

The Debian source package remains available at
`https://deb.debian.org/debian/pool/main/h/hol-light/hol-light_3.1.0+git20260619.orig.tar.xz`.
Its SHA256 is `31414bb6b50fdadb6d56fd011d1bdc9b8eeca360e16885c10e44edee7b98de72`.
All 39 packaged source files match the separate historical SHA256 pins in
`verification/logs/hol-native-core-source-provenance-v1.json`.
The generated `hol_fast_src.ml` is recovered from the unchanged `verify.sh`
heredoc and also matches its recorded hash. A source-only reconstruction with
the original virtual paths reproduces `hol_fast_inlined.ml` exactly:
`e35a0b8515039c5ad3787abf4f1c2a4998ddb2ecefd8614acd4c454ecdf6710e`.
The proof kernel `fusion.ml` matches
`29544be92d9cc1e6b3b59ba5b210604b9a748366a68b3bcdc2619717d68fd98a`.

The repeatable recovery command is:

```sh
python3 verification/cloud/recover_hol_sources.py \
  --archive /workspace/.proof-native/hol-source-downloads/hol-light_3.1.0+git20260619.orig.tar.xz \
  --destination /workspace/.proof-native/hol-core-sources-v1 \
  --receipt verification/cloud/hol-core-source-recovery-v1.json
```

It was executed successfully, writes only fresh output locations, and refuses
to replace existing evidence. The receipt states the authentication boundary:
TLS and the HTTPS Debian `.dsc` checksum for the archive; independent historical
SHA256 matches for all recovered core source bytes. The `.dsc` OpenPGP signature
was not checked. No compiled artifact is imported from the source archive.
The optional Debian `-2` patch archive changes only test working directory and
OCaml 5.5 parser selection; neither affects this OCaml 5.4 core reconstruction.

## Fresh bootstrap driver

`bootstrap_hol.py` builds `pa_j`, `Bignum`, `Hol_loader`, `Hol_fast`, the unchanged
historical `hol-native-new-core-audit-v1.ml`, and the new `hol_core_ledger.ml`.
It requires OCaml 5.4.1, Camlp5 8.05.03, Zarith 1.14, and camlp-streams 5.0.1.
The parser source is `pa_j/pa_j_5.4_8.04.00.ml` from the pinned archive.
All `.cmi`/`.cmo` files are fresh Linux outputs; original Mac interfaces and
processes are not required for this separate generation.

Every build, link, metadata, and bootstrap command uses the shared reviewed
`linux_job.py` runner and serial lock. The initial profile is a 1 GiB process
group RSS cap, 7 GiB effective-memory reserve, 90-second command limits and a
180-second bootstrap limit. Seven GiB exceeds 20% of this container's 32 GiB
limit. Failures and refused admissions remain separate receipts. The shared
runner must be approved before launching the driver.

Bootstrap acceptance requires the exact three HOL source axioms
(`ETA_AX`, `SELECT_AX`, `INFINITY_AX`), empty hypotheses, the historically exact
112 definitions and 34 rewrites, and a freshly constructed closed reflexivity
proof. Full axiom/definition/rewrite terms, proof hypotheses/free-variable
counts, types, and constants are serialized. The historical auditor checks
the axiom terms, while the new parser checks markers and ledger completeness.
Nine synthetic parser tests pass, covering missing/duplicate/reordered markers,
missing or misindexed entries, malformed hex, explicit exceptions, hypotheses,
and an open proof witness. These are parser tests, not HOL proof executions.

A successful bootstrap establishes only this fresh core and its audit. It does
not recreate registry 446 or accept stage2, stage3, or the full port.

## Stage2 and stage3 remain conditional

The stage2 v4 contract requires 35 object initializers: 31 original proof
sources and four controls. The historical build count of 33 is 31 sources plus
prestate/export controls; admission/server are the other two controls.
The exact contract has 146 named exports, 37 direct declaration bindings,
46 registration witnesses, and a prospective registry of 481. The actual
generated definition delta remains unknown. The historical prestate is 1958
definitions and 34 rewrites; constants/type counts were not measured there.

The stage2 proposal pins 492 ML path records representing 259 unique hashes.
A content search of current `hol-light/`, `verification/logs/`, and the newly
recovered core finds every one of these ML source hashes. This is source
availability only; it does not establish a runnable dependency closure or
fresh interface/object compatibility. Rebuild a consistent Linux generation,
replay and audit the base, then apply the exact export/state/runtime contract.
Do not reuse historical parent PID/session claims or rewrite old receipts.

Stage3 remains a conditional 32-source/129-export plan. Its four absent
original interfaces are `Source_shift_iota_run`, `Source_shift_core_app`,
`Source_shift_core_projection`, and `Source_shift_core_body`. Fresh Linux
interfaces may be built in a separately reviewed generation; their hashes
must be new evidence, never substituted into the historical interface plan.
All exact stage2 acceptance and stage3 audits remain required.

## Fresh project source and compiler namespace recovery

`hol-project-reconstruction-manifest-v1.json` locates exact local source bytes
and historical runtime descriptors for all 342 project units in the historical
baseline and all 31 pending stage2 proof units. The historical 446-unit registry
also contains 55 toolchain/core units and 49 process-control/audit units. The
manifest reports no missing source bytes, descriptors, uncovered baseline
units, or unresolved historical runtime dependencies. Those are metadata
checks, not proof or compilation results. In particular, the 49 old controls
contain Mac paths, process identities and servers; they cannot be treated as
portable initializers or silently counted as reconstructed Linux units.

Original object interfaces import more modules than their runtime initializers.
A clean route is available without assuming compatibility with Mac CMIs:
all 774 source hashes in the historical base catalog exist locally, and the
exact original `verify.sh.snapshot` is recoverable from Git commit
`370dd04047de7f299e3fa42a9194537b9a7584d8`. Its SHA256 is the sealed checkpoint's
`c1a420ac6b4a17152d3f5546925c0f05314d323d217484dd7f75c089cb487df9`.
The existing `build_foundation.sh` also exactly matches that checkpoint.
The foundation, `Con_leche`, and frontend compile order matches the catalog's
774-unit order exactly; three terminal test/Compute modules are outside it.

`hol_compile_support_manifest.py` recovers those exact cumulative compiler
`-open` scopes into `hol-compile-support-manifest-v2.json`. Each compact scope
has its expanded ordered list hash, and all 774 expansions were checked against
the initially generated full lists. Of the 774 sources, 320 are baseline
runtime members and 27 are pending stage2 members. Another 22 baseline and four
stage2 source units need separate compiler namespace recipes. Additional
interface-support objects must not be linked into the proof runtime merely
because they compile; replay still needs the reviewed runtime order, exact
export ledgers, kernel-state checks and lifecycle correspondence.

The approved bootstrap and foundation recipes have not been changed by this
metadata work. No compiler, linker or HOL job ran during this reconstruction.
