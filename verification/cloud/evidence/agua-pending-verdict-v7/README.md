# Isolate the phase error and decode stored fields

The [plan](plan.json) keeps all seven targets, 2,013 modules and
24,187 imports from [v6](../agua-pending-verdict-v6/README.md).
It changes two proofs. AguaLPendingDriver reduces DriverResult in
the error branch and uses `discriminate Run` to avoid searching
other hypotheses. AguaLEnvPromoteVg transports each array read
along its field equality before decoding, as in the checked
compilation of AguaLEnvRecCi. The 1,333 ELF source and dependency
records retain their audited selection digest.

The diagnostic build and kernel audit remain open.
`full_port_complete=false`.
