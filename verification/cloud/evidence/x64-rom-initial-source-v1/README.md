# Initial ROM reader on the actual presized heap

The [source draft](../../../../rocq/AguaLInitialReader.v) follows the
first string and its anonymous child. It connects the two loaded
pool bytes to the inlined hash loop, lookup and push. The proposed
equation distinguishes fuel below four from larger fuel, retains
the pin prefix and length bounds, and specifies both returned
words and the resulting heap. No success assumption is added.

The [ABI draft](../../../../rocq/AguaLInitialReaderAbi.v) specializes
the equation, relates the original reader and prepends the event
to the remaining history. The [driver](../../../../rocq/X64DriverInitialReader.v)
combines the source result with the paired machine trace. It does
not establish success of the 50 and 16 later reads, machine fuel
sufficiency or the rest of the checker.

[Both planners](comparison.json) selected 1,702 sources and 24,827
imports. The [comparison](compare.py) checks 46 proof blocks and all
44 exported names in the [extra report](queries.json). Keep the
four targets from paired ROM v4 and add the mapped reader and its
report. This is a source projection over a failed trial. Replan
against the latest vector proof before execution. Both reports and
all original targets must pass their checks before audit.

No new compiles or kernel results. `proof_acceptance=false`,
`full_port_complete=false`.
