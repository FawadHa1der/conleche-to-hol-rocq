# First queue translation attempt

[All 3,020 prerequisites](check-origins.log) were reused, including
163 from the main worker installation build. The proof of uniqueness
used a substitution that selected a different head equality and left
a head goal for the tail induction. The [source diagnostic](diagnostics.json)
and [archive comparison](restore.json) retain that failure. See
[the explicit rewrite](../agua-pending-rich-queue-v2/README.md).
`full_port_complete=false`.
