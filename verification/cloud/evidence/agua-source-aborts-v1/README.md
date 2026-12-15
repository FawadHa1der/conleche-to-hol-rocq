# Abort codes without the x64 dependencies

[AguaLAbortClass](../../../../rocq/AguaLAbortClass.v) uses the exact
64-bit AND and right-shift operations on the L error code. The proposed
`checker_listed` theorem applies the reason table to every failed
source call, including missing names, bounds errors and exhausted fuel.
[AguaLNoVerdict](../../../../rocq/AguaLNoVerdict.v) covers the smaller
set of 1,520 functions whose errors have class zero.

The previous [table inspection](../agua-elf-abort-classes-v1/README.md)
still applies. The two data inputs and their generated file are unchanged.
The [new plan](plan.json) has 395 modules and 5,155 imports. It replaces
the earlier three-target plan for the initial test. The old dependency on
the machine driver brought in 1,323 modules just for AguaLNoVerdict.
The driver now proves the low-bit calculations identical by reflexivity
in the separate [integrated plan](../agua-pending-verdict-v2/README.md).

The v6 compiler origin has matching source digests and imports for 391
modules. `full_port_complete=false`.

## Linux attempt

The [origin check](check-origins.log) verified 394 compiler records.
The runner reused 391 and compiled AguaLAbortSites in 2.46 seconds,
AguaLCheckerVerdictData in 1.14 seconds and AguaLAbortClass in 4.79
seconds. AguaLNoVerdict exceeded the 300-second limit. Its empty log
cannot identify the slow step. No recursive audit ran.

[Build evidence](build.tar.gz) includes the staged sources, runner,
receipts, resource samples and failure. The [new objects](new-compiler-outputs.tar.gz)
cover the three successful compiles. The 391 originals remain in the
archives referenced by the v6 lineage. See the archive SHA-256 sidecars.

The focused [timing trials](timing-trials.tar.gz) use the same 394
compiled dependencies, a fresh staging directory per source and
`coqc -time` under the Linux runner. The first three have a 120-second limit. The last has a 40-second limit.
The archive includes the trial runner, inputs outside the previous
build, output files and all failures. These trials receive no build
or kernel credit.

* `nv-trie-v1` timed out at the end of `error_class`, before reaching
  the proposed lookup index. The last completed tactic was the
  application of `X64Words.eqb_spec`.
* `nv-linear2` computed a separate zero test immediately and reached
  the case split, then stalled during conversion with a concrete
  64-bit mask.
* `nv-linear3` handled the error cases abstractly but still timed out
  on the final specialization.
* `nv-linear6` isolated the Boolean equality lemma, made the word
  calculation locally opaque for the abstract argument and restored
  transparency for `checker_closed`. The whole command took 5.52
  seconds. The original list and string decision procedure took 2.572
  seconds to evaluate. Both printed theorems were closed.

The [fresh build and recursive check](../agua-source-aborts-v2/README.md)
use the exact last source with the normal compiler flags.
