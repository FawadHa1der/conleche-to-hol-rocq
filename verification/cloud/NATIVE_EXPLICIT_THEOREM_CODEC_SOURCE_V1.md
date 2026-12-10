# Native theorem audit codec: uncompiled source milestone

This additive packet contains `CanonicalHash.lean` and `StructuralJson.lean`,
uncompiled fragments intended for the unchanged eleven-import alias frame.
Neither fragment invokes an audit, reads an environment, calls a kernel,
performs IO, or emits a report. All actual proof/runtime/resource/acceptance
flags and `full_port_complete` remain false. M1, the original aliases/imports
and the separately frozen seven-name binding contract remain unchanged.

StructuralJson traverses raw Name, Level, Expr, BinderInfo, Literal,
Substring.Raw, SourceInfo, Syntax/Preresolved, DataValue and ordered MData
constructors. It serializes all eight ConstantInfo variants and every logical
field, including ordered universe lists, raw types/values, mutual groups,
recursor rules, reducibility/safety and inductive/constructor metadata. Raw
strings and substring byte offsets are preserved. Metadata duplicates/order
remain in arrays. No foldConsts, cached hash/pointer, pretty expression, opaque
axiom list, or graph shortcut substitutes for constructor traversal. Extern,
csimp and Option Name helpers preserve the corresponding raw getter views.

CanonicalHash explicitly sorts object keys by Unicode scalar sequence, emits
non-control scalar characters directly, preserves array order, rejects JSON
numbers, and implements the exact M1 canonical escaping including `\b`, `\t`
and `\f`. It does not use Json.compress: retained selected Json.Printer uses
different escapes for those controls. Names/types/proofs are serialized first;
canonical hashes bind those exact bytes, never pretty strings.

The SHA-256 helper is new source code. It implements standard64 rounds with
32-bit modular words, big-endian word parsing, exact padding and a big-endian
64-bit input bit length, rejecting byte length >=2^61. The output is exactly
eight eight-digit lowercase hexadecimal words. It uses the retained selected
UInt32 bitwise/shift/add source APIs and String.toUTF8/ByteArray representation.
Those APIs have runtime overrides; this packet does not authenticate their
compiled providers or prove the helper correct. It does not claim an installed
cryptographic API exists. The externally supplied emitter identity remains an
independent collector binding, never computed as a self-referential source hash.

The private block function is called only with eight state words and a64-byte
slice after padding. Its array `!` accesses require those internal dimensions;
the source calculation and boundary fixtures inspect this design, but no Lean
proof of their bounds or totality is claimed. Partial recursive canonical,
Syntax and Expr traversals are audit implementation code. Their actual safety,
resource fit, runtime representation and inclusion in compiled-trust inventory
remain open. Tiny Python fixtures do not authorize a whole-environment memory
or execution budget.

The342 supplied checks comprise exact source constructor/field coverage plus
Python-transcription known-answer and edge fixtures. SHA checks include the
fixed empty/abc/standard multi-block/million-a digests and independent hashlib
comparisons across padding/block boundaries and all byte values. Canonical
checks compare an independently written traversal to Python's fixed canonical
JSON, including every ASCII character, Unicode boundary scalars, nested objects,
duplicate-preserving metadata, forbidden numbers and surrogate rejection.
Every frozen grammar constructor is exercised as synthetic data. These are
**not executions of either Lean fragment**: actual known-answer/roundtrip checks
of the exact compiled Lean source remain required before implementation use.
The field census is a source check, not an elaboration or semantic proof.

Selected owner bytes are retained repository snapshots. Prior Name/Level/Expr/
Syntax/ConstantInfo/Json sources retain their recorded distribution-inventory
authority. UInt32 Basic/BasicAux and String Basic/Defs come from the separately
successful E7 capture V3, manifest
`ded81e41974b2c05016714d0444c64a678dff2d6afc695bb3f01f0a5395336eb`;
its failed V2 is not used. No current prefix, binary, object, process, proof
lock, network or source checkout was accessed. No import was added.

Remaining source work is the actual checked-environment and compiled-view
enumerator, root kernel judgments, raw/alpha/alias comparisons, independent
graph calculations, exact record construction and stdout-only emitter assembly.
These helpers do not produce sourceAuditComplete. Their eventual file/hash and
all new declarations must be added explicitly to E7 and the external provider
contract. Any implementation/grammar correction requires a separately frozen
successor; none of the old records is retroactively changed.
