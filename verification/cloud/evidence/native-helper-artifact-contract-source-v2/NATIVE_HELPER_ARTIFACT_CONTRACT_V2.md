V2 corrects one missing-sidecar freshness case in the frozen V1 pure artifact
contract. The V1 source, tests, plan, evidence and independent review are
preserved. The separate diagnostic and review limitation addendum record that a
complete-sidecar freshness baseline passed, while deleting only a recognized
before-sidecar incorrectly failed the earlier complete-artifact check.

The only contract changes are:

- `validate_artifacts` takes a primitive boolean `allow_missing_hashes`, false by
  default. When enabled, only a recognized hash sidecar absent from both the
  inventory and payload map may be skipped, and its regular target artifact and
  target payload must already exist.
- Only the before-freshness call enables that exception. The final after-state
  still requires every registered artifact and correct recomputed hash sidecar.
- The existing transition check admits creation only of such a recognized
  sidecar for an existing target. It still rejects new compiled artifacts,
  missing final sidecars, forged hashes, incomplete target artifacts, changed
  source/Git/control frames and replaced file identities.

The V1 catalog, facet graph, path formulas, runtime-source hash formulas, trace
descriptor checks and all other source bytes are unchanged. Its source-only
catalog observations remain observations of that identical catalog code; no
concrete registry or actual capability was instantiated in either version.

The full scope and limitations in `NATIVE_HELPER_ARTIFACT_CONTRACT_V1.md` continue
to apply. In particular this pure increment does not authenticate its caller's
inventories, validate setup semantics, reconstruct facet dependency hashes,
accept warnings, observe LLVM capability, replay actual prerequisite audits,
operate processes/locks, or establish compiled-artifact/ISA semantics. It is not
a runtime dispatcher, worker or completed-phase auditor. All actual anchors and
resource approvals remain unfilled; `full_port_complete=false`.
