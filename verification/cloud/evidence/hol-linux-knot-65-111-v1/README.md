# HOL promise prerequisites, first attempt

The source selector checked the next 47 sources, 300 named exports,
107 declarations and four type bindings. The runner verified the
405-source predecessor, copied the 71 dynamic units by digest and staged
the ordered extension. The bootstrap and four source units compiled.

The [archive](build.tar.gz) preserves the failure of command 6 in
source_cached_key_depth at line 46. The pinned Hol_fast subset does
not provide ARITH_RULE. The remaining selected sources also use
ARITH_TAC and ASM_ARITH_TAC. Retain the pinned kernel and all source
statements. Use proofs from existing natural-number lemmas to discharge
these arithmetic subgoals. No live HOL proof ran in this attempt.
