# Return from rom_name with the first string handle

The successful outcome of the [interner](../agua-worker-nstr-entry-v5/README.md)
should reach the caller with the Eq handle and cursor 12 after eleven
more instructions. The draft keeps the exact execution bits across the
guard, the internal call and this return. It retains the exhaustion
alternative and derives the saved slots using the caller frame and a
deterministic prefix. This is a focused compile-only request.

The [plan](retry-plan.json) rehashes all 1,676 sources and reparses
7 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,669 verified reuses, 5 new successes,
1 direct failures and 1 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,439 files and the [origin check](check-origins.log) verified
1,674 successful compiles across 22,097 files.

Five of the seven additions compiled. This includes the successful
eleven-instruction return and the caller origins. The [byte
comparison](return_bytes.py) checked the [52 bytes](bytes.json),
instruction boundaries, the error branch and the common epilogue
against the pinned ELF. This comparison supplies no execution proof.

X64RomEqCaller reached the 300-second wall limit inside stack_copy
at the first copy bound. The monitor recorded a resource stop and
the driver verified the timeout. This blocks X64DriverRomEqSlots,
so the four outer slot conclusions still await checking. The x64
trace for the successful return retains the original premises and
the exhaustion alternative.
No new kernel credit is claimed. `full_port_complete=false`.
