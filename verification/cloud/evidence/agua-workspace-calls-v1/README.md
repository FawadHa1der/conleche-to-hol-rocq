# Workspace counts and worker memory

**Compiler selection only.** The [plan](delta.json) extends
[the open graph targets](../agua-open-graphs-v1/README.md). Run this
selection once, using the same origins, in place of that smaller build.
The [receipt forecast](forecast.json) found 3,256 reusable modules and
52 new compiles in the 3,308-module closure. The plan is relative to
[the request base](../agua-elf-request-rows-v1/plan.json).

The new sources track both the address and the length of the original
member vector through the sorted shape. The returned pass record saves
that shape and both constructor group fields in one execution.
[The group traversal](../../../../rocq/AguaLPendingIwCtorsGo.v)
requires equal member and former counts. The installation call supplies
this equality. Each group stores the associated width from the original
member. The later count uses the same allocated rows, in the same order.

[The former count](../../../../rocq/AguaLPendingIwFormer.v) and
[constructor count](../../../../rocq/AguaLPendingIwCtors.v) use
`Reached` and `Sites`. No extra bound on the physical length of
array 200 is assumed. The [recursor guard](../../../../rocq/AguaLPendingIwRecPins.v)
uses the same allocated rows. Equality of the recursor counts remains open.

[The worker proof](../../../../rocq/AguaLPendingPersistentVisit.v)
uses a checked call graph for preservation of persistent tables during
scratch use. It still needs observations of the graph at worker return
and preservation of live string, literal and universe-list slices.
Installation and the correspondence of individual calls are separate.

No compilation or kernel result is claimed. `full_port_complete=false`.
