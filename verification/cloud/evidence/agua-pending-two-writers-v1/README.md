# From option parsing to the open request

[The ELF inspection](strtol.json) covers 42 bytes at file offset
1494240. They include the 32-bit strtol result test, the path with
no option, both error destinations and the open CALL. [37 tests](tests.log)
passed, including 73 binary and 35 source mutations in the new tests.

[The run](diagnostics.json) verified 2,127 Linux compiles. The
ten new ones cover the bounded byte comparison, the two routes
to open, and the reduction to two possible calls that can lose an
EREC record. AguaLELFMainCompare needed explicit arguments to
store_word_frame. See [the next build](../agua-pending-ind-residual-v1/README.md)
for the fix and the remaining inductive case.

The successful path requires the current argument pointer to be
readable and a compatible external return. It ends at the request.
No real file service, recursive check or full correspondence is
claimed. `full_port_complete=false`.
