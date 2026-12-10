# Native theorem emitter: finite input channel source

This additive source contract is the exact seven-name channel authorized by
root. It is not an observation of any environment value or a runnable audit.
`EmitterBindings.lean` is an uncompiled fragment for the unchanged eleven-import
alias frame; it contains no invocation. M1, the original aliases/imports and all
historical records remain unchanged. `full_port_complete=false`.

| Environment name | Type and meaning |
| --- | --- |
| CONLECHE_AUDIT_NONCE | Required64 lowercase ASCII hexadecimal bytes; invocation binding. |
| CONLECHE_AUDIT_CANDIDATE_SHA256 | Same closed type; collector's independently authenticated alias candidate identity. |
| CONLECHE_AUDIT_EMITTER_SHA256 | Same closed type; collector's independently authenticated complete emitter source identity. |
| CONLECHE_AUDIT_RUN_CONTRACT_SHA256 | Same closed type; independently reviewed outer run contract identity. |
| CONLECHE_AUDIT_SOURCE_AUTHORITY_SHA256 | Same closed type; externally authenticated selected-source authority manifest. |
| CONLECHE_AUDIT_TOOL_AUTHORITY_SHA256 | Same closed type; externally authenticated selected-tool/provider authority manifest. |
| CONLECHE_AUDIT_COMPILED_OBLIGATIONS_SHA256 | Same closed type; independently bound unresolved compiled-obligation manifest. |

The closed Field type has exactly seven constructors. Its only environment
lookup is IO.getEnv applied to that finite mapping; readValues requests each
field once in the listed order. Missing or malformed values fail. No default,
whitespace trimming, upper-case folding, decoding, broad enumeration, extra name,
file read, dynamic code, subprocess, or artifact write is part of the fragment.
Errors identify the field only and never print its supplied value.

These digests are **echoed external bindings**. They do not show that the emitter
read or authenticated itself, its source/toolchain/provider files, or a complete
environment. The independent collector must hash the exact run inputs and
crosscheck the emitted bindings, nonce, stdout/ACK and all actual observations.
The source does not contain its own SHA-256, so no self-referential hash is
introduced. The outer exact environment policy must separately supply these
seven values and authenticate all other permitted environment fields. This
fragment does not prove that other environment names are absent.

No M1 raw field or grammar changes. Header candidate/emitter/run-contract/nonce
and compiledObligations.manifestSha256 come from these bindings. Header
authorities is narrowed to exactly two ordered rows:
source-authority-manifest/source-manifest, then
tool-provider-authority-manifest/tool-provider-manifest, each with its supplied
SHA-256. A future external run contract must require precisely those rows.
Observed mainModule, complete constants/csimp counts and module origins are
computed separately by the future emitter, never filled from these bindings.

The proposed providerRef label is `origin:` followed by the canonical JSON of
the observed module origin, using M1's exact local/imported origin structure.
It is only an external-table lookup key; matching it authenticates no selected
artifact or per-constant resolution. The complete independent provider table,
private/IR companions, enumeration and actual source/kernel/provider identity
remain unresolved suppliers. This naming proposal grants no broader file access.

Retained selected IO source declares IO.getEnv : String → BaseIO (Option String).
The selected compiler/elaborator frame supports the IO lift; actual compiled
behavior, imports, namespace resolution, source compilation, initializer effects
and E7 still require review and eventual authorized checks. Pure Python fixtures
test the source-level finite mapping/shape and the equivalent string predicate;
they do not execute or prove the Lean fragment. Every actual execution, audit,
proof, resource and acceptance flag remains false.
