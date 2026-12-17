# Isolated frontend datatype diagnostic

[The preview](preview.json) binds six datatype declarations and
twelve induction and recursion witnesses from Scan and Export_c.
The two prerequisites are kname and kernel_error from Con_leche.
The [four source tests](tests.log) exercise extraction and pin checks.

The diagnostic will load only those eight definitions on the pinned
HOL Light core. The trace is for checking the independent model of the
nested recursive types. The complete modules still need compilation,
kernel replay, reconstruction and independent review in their actual
position after the split installer.

`registry_credit=0`, `proof_acceptance=false`, `full_port_complete=false`.
