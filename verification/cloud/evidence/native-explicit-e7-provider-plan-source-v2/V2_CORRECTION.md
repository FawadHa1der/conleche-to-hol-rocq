# Narrow candidate-path bound correction

Independent V1 review found that the selected or unselected package-candidate fields were only compared to constructed strings. A legal 4,096-byte unselected search root yielded candidate paths beyond the documented 4,096-byte path limit. V1 could accept these consistent strings while keeping every actual authentication flag false. The independent retained probe is at `verification/cloud/evidence/native-explicit-e7-provider-plan-independent-source-v1/candidate-path-bound-probe-v1.json`.

V1 remains immutable. V2 adds exactly two calls to `absolute_path`, one for `packageDirectoryPath` and one for `rootOleanPath`, after exact path-construction comparison and before candidate selection. No route, source authority, schema, role ordering, graph/meta, supplier or authentication behavior changes. The document remains E7ProviderPlanV1; this is a corrected implementation of its existing path contract.

The full 171-case test source changes only its output/source directory from V1 to V2. The 21-case supplemental source changes only the checked hashes of that relocated test source and corrected validator. Schema, factory, contract and uninvoked supplier design remain byte-identical. Additional guarded cases exercise ASCII and multibyte UTF8 boundaries, exact 4,096-byte derived paths, over-bound unselected candidates and the preserved V1 acceptance witness. Every positive remains synthetic and unauthenticated.

Independent source review of V2 is required. This packet does not observe providers, decode ModuleData, supply semantic/kernel success, authorize execution or complete any proof. `full_port_complete=false`.
