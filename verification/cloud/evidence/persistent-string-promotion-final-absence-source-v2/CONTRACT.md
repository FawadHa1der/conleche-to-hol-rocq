# Final V8 absence collector source V2

Frozen V1 is blocked: its global leader sort requirement rejects valid output
from the unchanged V8 `later_history`, which appends later receipt leaders to
the historical baseline. The independent V1 counterexample and source review
remain preserved and are pinned by this successor. No V1 activation or scan is
inferred from that source-only counterexample.

V2 removes only that global ordering predicate. It retains the 236-leader and
20-control consistency checks, the complete typed V6 leader validation, unique
groups, full supplied leader vector in its original order, strict raw parser,
control-PID exclusion and unchanged V8/V6 full absence validation. It does not
sort or rewrite the root-accepted preparation result. A fictional 234-leader
baseline with high PIDs followed by two lower-PID receipt leaders is accepted
by both the unchanged full V8 validator and V2 with the exact supplied order.

Three source paths move to V2: SELF, ROOT_REVIEW and ACTIVATION. OUT stays
`evidence/persistent-string-promotion-final-absence-v1`; preparation/history
paths, exact ten-field activation, fourteen-field preparation, seven-field raw
report and thirteen-field absence schemas are unchanged. Root owns observation
of actual destination state and complete actual preparation acceptance.

Every other function and the remaining module AST are identical to V1,
including all raw-scan, `GroupScanRefusal`, admission reread and failure-lifecycle
logic. The V1 contract remains applicable except its implied globally canonical
leader order. The V2 command and root-disposition templates remain inert; root
source clearance, exact actual prepared hash and fresh root activation remain
required. No actual preparation, scan, resource, process, archive, toolchain or
Git action was performed. `full_port_complete=false` remains fixed.
