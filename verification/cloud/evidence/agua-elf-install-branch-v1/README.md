# From the checker CALL to declaration reads and the acceptance branch

[AguaLELFInstallBranch](../../../../rocq/AguaLELFInstallBranch.v)
is a draft. It combines the actual checker return with the branch taken
by print_verdict on the same execution and choice stream.

* A taken acceptance branch requires a live check, a prepared parsed
  state, the original tag and name loads for every installed index,
  and successful pending checks on the installed heap. The returned
  memory relation uses the final heap from those checks.
* Failure of the Fast parser on any chunking of the input implies
  the other branch. The result distinguishes a resource exit, the
  direct rejection word, and an error in phase A. The statement does
  not assert that all parser failures give the same exit code.
* QueueAgreement is an equivalence. It still requires the group
  pointers to decode before it yields a unique queue. The statements
  leave the declaration-level meaning of the checks, fuel adequacy
  and the connection to startup and output open.

The [plan](plan.json) has 5,221 modules and 66,000 imports. It retains
all 5,172 module names and import lists of the [prior plan](../agua-elf-installation-v2/README.md).
AguaLEnvRecCi, AguaLPendingDriver and AguaLPendingProgram use the newer
source hashes from [the verdict build](../agua-pending-verdict-v9/README.md).
All 2,013 entries of the [recursive selection](../agua-pending-verdict-v10/README.md)
and all 1,564 of the [scanner and read plan](../agua-install-row-reads-v1/README.md)
match exactly. Of the current entries, 2,442 have candidate compiler
markers across the verdict, Main race, reset guard, push/writer and
anonymous reader builds. At least 2,779 need compilation.

Check the smaller scanner and read plan first and reuse its verified
receipts. This combined plan is provisional. Its new roots still require
coqdep, compilation and complete recursive checking. `full_port_complete=false`.
