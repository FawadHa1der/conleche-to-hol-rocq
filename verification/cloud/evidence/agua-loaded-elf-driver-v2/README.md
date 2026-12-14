# Checker call on the mapped ELF

This [plan](plan.json) covers 1,328 modules and 18,248 project imports.
All [source pins](pins.json) matched before launch. The source analysis
remains provisional until coqdep and the compilation pass. The
[dedicated audit profile](../../AGUA_ELF_AUDIT.md) keeps the ordinary
compiler limits and a separate ceiling for the integrated kernel run.

## Intended statement

AguaLELFChecker.elf_driver_outcome starts at the relocated ca_start with
an external ABI call, separation and file premises. It asks for a finite
bound and a return witness for every choice stream. The step function
looks at current memory. The postcondition retains the instruction bytes,
the caller's return address, unsigned stack increment without wrap,
saved registers and a staged result.

For the pinned ConAgua revision, compare Final/DrvAbi.lean lines 31–51
and 181–191, Final/Statement.lean lines 133–135 and L/Semantics.lean
lines 61–63. The new guard proof handles insufficient allocation and
either oversized buffer. Indexing ProgramOutcome by Error OutOfFuel
in the rejection case forces RDX to one since the other branch reduces
to False. This does not assert fuel exhaustion in an upstream run.

For every nondeclining status, the allocation and both signed-length
tests must have passed. Success with ACCEPT requires that the original
pre-inlining program accepts, either immediately or in phase B using the
first heap and unmarked bound. Status two must identify the source error
word, with a further lemma identifying a nonzero tagged abort. Status
one remains a possible resource exit.

## Scope

A return witness does not assert the first visit to the return address.
The file predicate constrains the four slices checked against the pinned
ELF. Unrelated bytes and external relocation values are parameters.
Hardware ISA correspondence, the external loader and harness, and the
upstream TwinAccepts and TwinVerdict bridges remain separate obligations.
Neither this plan nor static statement review gives proof credit.
