# Characterize the remaining mutex obstruction in the shutdown model

The [full and incremental plans](comparison.json) retain all 1,743
modules and 27 roots of [the acquired shutdown proof](../main-stop-acquired-v4/README.md).
Four new modules add 22 proof blocks and five assumption queries.
The [forecast](profile-forecast.json) selects all 1,743 prior compiles.
Unpack delta.json against the predecessor plan with rocq_plan_delta.py
before launching the Main profile.

The criterion concerns a valid shutdown state at SetBegin in the
existing suffix transition relation. The proposed witness reaches
Next within 26 steps if there is no mutex owner at PopRunning. The
converse concerns only this transition relation. The initialization
result uses the stated prefix and later worker execution assumptions.
Runtime correspondence, scheduler fairness and the remaining cases
of the complete installation remain open.

No proof credit is inferred from the source plan or forecast.
`full_port_complete=false`.
