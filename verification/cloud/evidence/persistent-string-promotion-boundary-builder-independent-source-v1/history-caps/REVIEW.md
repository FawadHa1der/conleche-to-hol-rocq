# Narrow history, memory and gate composition review

No blocking finding was identified in the reviewed scope of materializer source
`917a3aa73b133d580765bf58b9c7577ae9d7e403cb9e6849b9541cfc9b353bff`.

The builder authenticates every supplied byte before invoking the exact pinned V8
helper. Its preparation path retains the V6 recipe and predecessor predicates,
full completed-auditor bundle, full source-bound 20-field absence and its 13-field
projection, and V8 later-history checks. Materialization calls the complete V8
26-field gate validator without changing it. Every later receipt parent must be
a positive primitive integer present in the declared controls; a named runner in
a single-command job must agree with it. Multiple commands may have distinct
parents, each explicitly covered. No actual history was read in this review.

Memory and RetainedSnapshot expose separate interfaces. The guard-facing bind
returns bytes or None, while retained snapshot bind returns a pair of lexical
Path labels, and nonretaining read returns the digest. LF-only snapshot iteration
preserves carriage-return bytes. These adapters do not establish physical path
identity, independent filesystem rereads or terminal snapshot closure; the actual
guard and outer retain those obligations.

The initial finite map still allows at most 8192 inputs, at most 256 MiB per leaf,
and at most 2 GiB total. Generated history shares those bounds. The independent
suite checks 8192/8193 counts and history count/total rejection, with the total
history test explicitly injecting numeric accounting to avoid allocating 2 GiB.
The constructor's leaf/total bounds were reviewed structurally, not exercised with
a giant allocation. Parts are exact ordered 48 MiB chunks with a shorter nonzero
tail. Parts mode refuses a whole path already present in the map and never
synthesizes a required whole leaf. Since fixed full validators may require whole
bytes, root must supply the whole representation in that case; there is no cap
waiver or input omission.

The 41 independent checks passed 15 acceptance cases and 26 refusal cases. The
history fixtures use real pinned V8 later_history and unchanged V6 collected-pair,
leader, and chronology predicates against fictional hash-consistent metadata.
There are no production-predicate spies. Attempt01 failed only because a test
expected the substring 'known control PID omitted' but the earlier correct
refusal was 'known control PID vector omitted'. Its exact source, empty stdout,
traceback and tool return are preserved. Attempt02 changes that expected substring
to 'known control PID' and passes. Production source was never edited.

Read scope was the named source files and source tests listed in review.json.
No actual runtime metadata, archive, part, object, process, resource, lock, compiler
or Git was accessed. Source-only checks do not authorize execution or establish an
actual boundary or proof. full_port_complete=false.
