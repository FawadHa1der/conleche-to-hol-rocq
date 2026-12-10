# Typed ModuleData header projection, source V2

This additive, uncompiled Lean fragment supplies a concrete semantic step for the E7 provider plan: derive its two-field header from a single typed `Lean.ModuleData` value. The current provider validator accepts a separate supplied header and does not authenticate its relationship to the supplied blob. This fragment does not by itself close that gap.

`ImportView` retains structural `Lean.Name` and all three import flags. The projection and restoration declarations cover all four fields. Ordered list projections preserve occurrences and duplicates. `HeaderView` retains `isModule` and the complete `imports.toList`; it intentionally does not recover the other `ModuleData` fields. Twenty theorem declarations express inverse, injectivity, field, length and order facts. None has been elaborated or kernel checked.

`fromModuleData` takes no separately supplied header. It composes the typed projection with a pure JSON constructor using the existing provider-plan field names. The accepted name route contains one to 128 string components, each one to 255 UTF-8 bytes, with no NUL, dot, slash or backslash; anonymous-only names and numeric components fail. Headers above 16,384 ordered import occurrences fail. The empty, non-module IR signature remains representable. The three olean parts and two IR parts keep their given order; no equality between IR headers and source imports is asserted.

The existing provider-plan validator is unchanged. Forty-five Python mirror/source checks cover eight flag combinations, exact key sets, duplicate order, the empty IR header, excluded payload fields, name restrictions and both import bounds. The tests validate a Python mirror against the unchanged validator; they do not execute Lean or prove that Lean and Python implementations agree. No theorem currently proves JSON injectivity, serialization correctness or decoder correctness.

## Preserved negative evidence and correction

The V1 source remains at `../native-explicit-moduledata-header-source-v1/ModuleDataHeader.lean`, SHA-256 `31ce8e5187ee8753fc498ae5e3f0e05fae623a06e18b7cf00ff75286054f8e0d`. The independent V1 review preserved a snapshot and identified an enclosing-namespace resolution defect: bare `Name` resolves to `ConLeche.Name` before `open Lean`. V2 qualifies `Lean.Name`, `Lean.Import`, `Lean.ModuleData` and `Lean.Json` with `_root_` and removes `open Lean`. V1 is not accepted.

The first V1 author check also failed because its source-text scan treated the word `import` inside an error-message string as an import declaration. Its exact failed tool return and original checker remain in V1. V2 anchors only the import-declaration check at line start. The other source scan restrictions remain unchanged. The V2 checker then passed 45 checks with actual tool chunk `5fb77b`, exit zero; the full tool arguments and return are retained. This is source/model evidence only.

## Remaining obligations

A caller can construct a `Lean.ModuleData` value. Its type provides no evidence that a particular decoder produced it. Before actual provider authentication, a reviewed supplier must bind the precise retained decoder and selected Lean toolchain, exact original file bytes, ordered dependency/part regions and their live lifetimes, actual returned `ModuleData` values, their projected JSON and output serialization. It must also satisfy the existing finite provider roots, path, source, part-role, alias and graph contracts. No such supplier or actual observation is added here.

Compilation must occur only in an authenticated, reviewed import frame. This fragment introduces no imports and does not alter the frozen eleven-import alias, seven theorem bindings, provider-plan V2, M2 transport or native graph. No compiler, runtime decoder, process, archive or production artifact observation ran. The source candidate remains awaiting independent successor review. `source_candidate_ready=false`, `actual_provider_authenticated=false`, `native_correspondence_complete=false`, `proof_complete=false`, and `full_port_complete=false`.
