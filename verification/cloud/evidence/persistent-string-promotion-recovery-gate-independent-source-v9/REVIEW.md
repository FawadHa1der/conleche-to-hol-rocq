# Independent V9 recovery source review

The reviewed V9 source fixes the demonstrated V8 actual-outer input-accounting
conflict. The canonical gate map is unchanged in meaning. Only the fixed Python
alias may be accounted against the fixed canonical Python pin, and only after
checking the exact observed alias hash, canonical observation, canonical pin,
lexical identity and resolved target. An alias entry in the input map is refused.
Every other observed path must resolve to itself. Neither observations nor input
pins are rewritten, and the real Snapshot's later finish checks remain intact.

I inspected the complete V8-to-V9 outer/guard deltas, the shared helper and the
V9 contract. Independent checks verify that the shared function and constants
are inlined exactly and that its unconditional call immediately precedes the
unchanged full recovery validation. Canonical Python is explicitly observed
before predecessor replay. All V6 module prefixes and prior unaffected
definitions are conserved; the entire guard differs only in exact versioned
source selection. The recovery module is byte-identical to V8. Recipe, resources,
destinations, field protocols and all eighteen inert actual anchors are unchanged.

There are 152 new independent checks: forty-four fixed-constant symbolic and
temporary real-Snapshot cases, plus 108 source/selection/conservation checks.
The real-Snapshot cases use temporary fictional files and show rejection of
alias retargeting and same-byte path/inode replacements. They do not open the
actual interpreter or its alias. Symbolic cases explicitly do not constitute
physical observations. All four author suites were independently reproduced:
213 component, 98 integration, 24 parent-control and 23 closure checks, totaling
358. Their output bytes match the frozen author outputs exactly. All tool
terminals are retained, including integration session10339 and its exit-zero poll.

The first author closure-fixture draft selected an earlier loop with the same
target names. I identified that selector before author execution; its preserved
successor selects the exact snapshot.files.items() loop. This was a fixture
draft correction, not an executed failure or a production-source change.

This review reads a finite source/control whitelist only. It does not follow
nested original-evidence descriptors, execute a guard or actual outer, read the
actual Python alias/binary, scan processes/resources, create a gate, invoke a
compiler, or claim proof acceptance. The inherited integration routing spies
remain explicitly scoped as fictional tests.

The materializer successor must maintain its own faithful lexical observation
view and invoke the same pinned helper; this source review does not accept that
separate successor. A new full preparation, actual terminal, process scan,
independent boundary, root one-shot issuance and fresh live admission still
remain required. The gate writer is a separate source review. Successful
preparation77953 retains its original exact-V3 scope and is not retroactively
treated as actual V8 dispatch acceptance. Frozen V8 evidence is preserved.

No blocking finding remains in this V9 outer/guard/plan/shared-helper packet.
`execution_authorization=false`, `compiler_launch_authorized=false`,
`proof_acceptance=false`, and `full_port_complete=false`.
