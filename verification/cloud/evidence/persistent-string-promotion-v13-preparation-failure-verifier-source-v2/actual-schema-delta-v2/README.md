# Independent actual-schema delta review

Selected draft02: ../validate_failure.draft02.py, SHA256 95e889cf96301299c6eb8dacb45385074bcc17daa9661e05abc48000eea0f569 (25574 bytes). Fixed inputs: ../INPUTS.draft02.json, SHA256 992789f13ac60101ec928a7cfec582ddb2814cf0395a0d978eef65e1aaae9219 (12768 bytes).

Root found two actual-schema mismatches before invoking draft01: its issuer receipt assumed an absent yield_time_ms argument, and its quiescence checks assumed fields from a historical schema. Draft01 and independent-v1 remain frozen and unselected. That earlier source/fictional review did not inspect actual envelopes; its pass was limited to that stated scope.

The draft02 review passed 120 checks, including 37 targeted fictional rejections. Changes are confined to the exact three-key actual issuer argument shape, the eleven-key actual quiescence record and its explicitly recorded values, fixed INPUTS descriptor, and selected source filename. The 34 fixed metadata descriptors remain unchanged. All other function bodies, strict chronology, failure facts, provenance checks and reader are byte-conserved. Baseline provenance/full11 tests were not repeated.

Root explicitly authorized bounded actual metadata key/schema inspection. This packet inspected 23 exact pinned JSON envelopes of at most 64 KiB each, and found no missing key among 229 resolvable literal accesses through explicit small-document aliases. It did not evaluate the actual full validator, its metadata validation helper, reader or main. Large binding/declared/checked maps, the full first journal and input-inventory were excluded. The small root preservation_inventory is included only as a schema envelope. The literal-access inventory is not exhaustive of dynamic row keys or semantic predicates; those remain root's complete metadata validation responsibility.

Fictional extracted issuer/quiescence predicates reject missing/extra fields, legacy invented claims, wrong root/session/authority fields, changed declarations/maps and known-pin conflicts. No actual clock, selected payload, consumer/provider, physical identity or absence observation occurred. The reviewed source declares output_absence_checked=false. Source review grants no runtime or proof acceptance, and full_port_complete remains false.

The manifest excludes itself, freeze.json and the later seal return to avoid self-reference.

