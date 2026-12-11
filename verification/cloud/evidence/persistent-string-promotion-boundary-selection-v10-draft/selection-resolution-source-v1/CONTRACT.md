# Source resolution driver

Selected implementation: `resolve.draft02.py` (`473950cada9ab0b21a1c3892c6be402180a7a84294b5f823aa03c7d2367466ce`).
The original `resolve.py` is retained as the authoring version. Its escaped path checks were corrected before operational use; it must not be invoked.

The root caller must authenticate the selected driver bytes and independent/root source clearance before invocation. The command is isolated Python with bytecode disabled, followed by the selected script, its SHA256, a root-selected role-contract path, that contract's SHA256, and a fresh direct child of the V10 directory named `source-resolution-observation-...`. The driver performs source resolution and advisory stat census only. Root alone executes the production observation.

It opens only the exact fixed template, exact known/pending source metadata, itself, and the root-supplied role contract. All source reads have 32 MiB per-leaf and 128 MiB aggregate retained-byte limits, exact SHA256 authentication, ordinary-file/no-follow checks and before/after snapshots. Parent-directory snapshots are not a race-free identity protocol. Content hashes supply source authority; this packet claims no payload/absence authority.

The exact reviewed planner03 derives the declared map. No initial path is added, pruned or recursively expanded by the driver. Nested role-contract references are descriptive only. The driver, resolved configuration, declarations, census and provenance do not select themselves; any later use must join a separately reviewed finite control map.

The single physical census calls only lstat/parent lstat, never opens physical payloads beyond explicitly named source metadata. It retains sorted per-path declared hashes, sizes and advisory snapshots. It reports the sum, largest leaf, sorted retained-prefix plus simultaneous chunks/join raw peak, and physical/provider necessary limits. Generated history, later U/K/R, all other live caller allocations and sampled RSS remain pending. A zero exit means these source-only necessary checks passed, not runtime admission; diagnostic limit failures produce exit2 after exclusive evidence publication. Structural/path/read failures raise and grant no authority.

Output is four exclusive files: configuration.resolved.json, declaration.json, stat-census.json and provenance.json. Existing paths are never overwritten. The provenance hashes the other three outputs and exact driver/role/source descriptors. It does not hash itself.

The 78 author checks use fixed source metadata and an explicitly fictional in-memory contract for planner integration. The fictional declaration is neither saved nor statted. Census boundary tests use fictional lstat results only. Temporary metadata fixtures are ordinary source tests. No real production declaration, census, consumer main, binding, history, acceptance, provider, proof, archive or absence job was run.
