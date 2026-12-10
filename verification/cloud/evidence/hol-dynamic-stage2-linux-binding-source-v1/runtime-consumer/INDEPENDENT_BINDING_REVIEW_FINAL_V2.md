# Independent narrow binding delta review V2

Final reviewed binding source SHA256:
`cbc7ef95bd771b174517d5e3567f16745d09ffbfc9711991dc2d4bf95a1c5131`.
The prior final V1 review and all earlier source snapshots remain unchanged.

This review covers the additive staged-source and direct-preprocessor origin
guards. Staged source paths now equal the exact `build/unit.ml` paths selected
by the immutable recipe's cwd and argv. Direct `pa_lexer.cmo`, `pa_extend.cmo`,
`q_MLast.cmo`, and `pa_j.cmo` loads require unique observed entries in the declared
search memberships, authenticated CMO artifacts and measured exact compilation
unit names. The binder does not guess precedence among those search directories.

The intermediate `1664fb...` source still accepted an unrelated historical CMO
renamed to the current core's `pa_j.cmo` path. That source, the failing fictional
rejection test and its result are preserved. The corrected source derives the
unique original `pa_j.cmo` path from the fixed accepted command receipts' exact
trailing `-I core pa_j.cmo` preprocessor arguments, requires its accepted input
hash, and requires the current parser artifact to name that exact original path.
The existing accepted-origin chain binds its bytes. After complete provider
metadata validation, all four selected objects must contain their exact expected
units: `Pa_lexer`, `Pa_extend`, `Q_MLast`, and `Pa_j`.

`test_independent_binding_path_corrected_v6.py` passes all 15 tests, including
the prior 10 independent checks and new staged-path, search-membership/origin,
historical-parser, renamed-parser and measured-unit mutations. The parser test
also rejects missing or ambiguous preprocessor arguments, an absent input hash,
an invalid digest and conflicting historical core paths. The complete consumer
suite `test_runtime_receipt_source_v10.py` still passes all 34 tests. Its only
fixture change from v9 permits the binding module's pure standard-library
`shlex` import. Consumer source remains SHA256
`f97fbb5fac89ea68618a8c8504eebbce422284894c96c3ab02af95248b888c9c`.

Disposition: no remaining blocking defect found in this narrow corrected delta
or the bounded regression suite. This is source consistency only. No production
origin/provider payload, compiler, executable, process, resource, archive, lock
or operational module was accessed or run. Readiness, execution authorization,
proof acceptance and full-port completion remain false. Actual runtime, provider,
outer and root-activation anchors remain null, with the concrete observer,
metadata reader, capture adapter, root review and actual execution prerequisites
unchanged from V1.
