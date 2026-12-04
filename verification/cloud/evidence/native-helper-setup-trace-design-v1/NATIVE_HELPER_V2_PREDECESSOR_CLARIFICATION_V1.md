The missing-before-hash exception in frozen artifact contract V2 is a pure
inventory-transition rule. It does not authorize deleting, replacing or editing
anything in an already audited helper state.

Before any concrete phase writes, its complete live predecessor inventory must
equal the externally anchored post-inventory of the accepted predecessor audit,
including path membership, bytes and identity metadata. This is the unchanged
requirement in `NATIVE_HELPER_BUILD_TRANSITION_DESIGN_V1.md` lines 35–42. A missing
or changed hash sidecar that was present in that accepted post-inventory fails
this prerequisite before the V2 pure transition validator may run. The caller
must not filter sidecars, regenerate an easier "before" inventory, or treat the
V2 exception as permission to repair that mismatch.

The synthetic V2 positive case starts from an explicitly supplied observation
where the sidecar is absent. It is not an accepted S1 post-inventory, and does not
show that any actual S1→S2 transition may remove a sidecar. The frozen complete
build validator requires every registered sidecar in its accepted after-state;
therefore a concrete S1 accepted under this contract cannot use the missing-
before-sidecar exception in S2 unless a separately reviewed, explicitly
authorized transition and audit first establishes a different predecessor.
No such transition is proposed or authorized here.

The pure validator remains useful for other authenticated predecessor contracts
that explicitly permit absent sidecars, but V2 does not authenticate or choose
those predecessors itself. The accepted default trees, completed staging
controls and every accepted predecessor audit remain immutable. This
clarification changes no frozen V1/V2 source, test, plan or evidence bytes and
adds no runtime permission, actual audit result or resource approval.
