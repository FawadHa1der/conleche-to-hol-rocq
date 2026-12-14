# Independent G7 anchor-key diagnosis

The canonical module SHA256 is `e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588`. Its `V13_G7_ANCHORS` schema declares `root_source`, while line 2196 incorrectly looks up `source_root`. The argv construction and preceding metadata reads already use `root_source` consistently.

The minimal repair changes only that subscript string. The independently reconstructed complete source would have SHA256 `ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd`. Every other source byte and AST node is conserved. The operation tag `archive87576.source_root_checked` stays unchanged: the fixed policy binds that exact tag to the correct root descriptor and complete 3,214-entry map. The peer tag separately binds its 214-entry map. Adding an alias or renaming policy tags is unnecessary.

The bounded review passed 53 checks, including 34 rejection cases. An AST survey covered 112 literal accesses across top-level named `*_ANCHORS` dictionaries and found only this invalid key; all six dynamic accesses resolve to finite valid loop domains. This survey does not claim completeness for every dictionary in the runtime.

Only `need`, `exact`, `same`, `flags`, and `v13_generation7_template_argv` were extracted and compiled. The original helper reproduces `KeyError('source_root')` before any representation handoff. The repaired helper returns the exact nine-token command, preserves the deferred template, and forwards both complete maps in order with the correct descriptors and tags. A recording stub checks metadata oracles; it does not execute the real representation provider, archive verification, or physical reader.

Only seven bounded source/metadata files were read. No full canonical module, capture, provider, archive, scan or proof job ran. No selected payload was read or statted. All writes are confined to this additive review packet. This supplies source diagnosis and regression evidence only, with no proof credit or runtime admission. `full_port_complete=false`.
