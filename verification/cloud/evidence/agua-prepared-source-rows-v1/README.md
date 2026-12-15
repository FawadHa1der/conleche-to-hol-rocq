# Byte scanner and prepared declaration rows

Source plan only. The two [targets](plan.json) cover 1,427 modules and
13,644 project imports. Use the ordinary Agua compiler profile. The
reset guards, reachable worker and push/writer origins are candidates
for incremental reuse. All source and dependency comparisons still apply.

[AguaLFrontAllFileFast](../../../../rocq/AguaLFrontAllFileFast.v) relates
a successful indexed scan of the actual input to the whole-byte parser
and to the Fast parser on arbitrary chunkings. Its statement distinguishes
an unterminated last line from a final newline. It needs a complete scan
history and a successful application of the records.

[AguaLPreparedSourceRows](../../../../rocq/AguaLPreparedSourceRows.v)
uses the decoded declaration relation and the physical declaration arena
at one prepared state. It relates the source declaration at each index to
its physical row and preserves the dependency edges. Joining this state
to the successful ELF path requires the larger preparation proof.

Compiler execution, all failure cases, and recursive kernel review remain
open. `full_port_complete=false`.
