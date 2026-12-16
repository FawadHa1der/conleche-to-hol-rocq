# Isolate the malloc CALL from capacity selection

The [first diagnostic](../agua-ordered-workers-v1/README.md) exposed
a word-array index parsed as an integer and an unreduced source
queue projection. The revision specifies natural indices at three
applications and unfolds the position choice before splitting cases.
All earlier statements are unchanged.

X64MainReadMalloc now proves a separate frame for capacity selection.
The CALL argument and stack write use an abstract input state.
The final proof uses the resulting equalities with the selected state
and call opaque. The [nine targets](delta.json) select 5,982 modules
and 76,742 imports. Four sources changed and five helper lemmas were
added. The [launch](launch-tool-return.json) keeps the same resource
limits, original evidence and failure behavior.

Compilation and recursive checking remain open. `full_port_complete=false`.
