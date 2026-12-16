# Stamped level equality cache

The [selection](delta.json) uses the
[request base](../agua-elf-request-rows-v1/plan.json) and the
[open comparison drafts](../agua-guard-open-levels-v1/README.md).
It has 3,143 modules and 36,692 direct imports. The [static inspection](inspect_clears.py)
matched the reset helper lookups, 15 clear calls, both final installation
paths, the worker drop and the compaction calls against the 1,819 generated
functions. See the [results](inspect_clears.log).

The entry proof traces a worker back to the actual scratch drop at
the end of installation or of a preceding check. The stamp bounds at
that drop imply an empty logical cache after reset. The other direction
of the proof tracks positive comparisons through ordinary insertion,
replacement, growth and rehashing. The theorem guard uses these witnesses
to relate its concrete output to the pure level comparison.

The old stamp bounds, graph growth to the worker heap, physical zero pin
at the prepared heap, and preservation through infer and whnf remain open.
All twelve scripts await compilation and recursive checking.
`full_port_complete=false`.
