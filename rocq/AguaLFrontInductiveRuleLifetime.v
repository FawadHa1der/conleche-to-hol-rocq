(** Complete rule metadata survives later workspace allocations and rule
    parsing whenever the real header grows and the old physical prefix is kept. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRuleOwnership AguaLFrontInductiveRuleSeen.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleLifetime.
Local Opaque U W add.
Theorem rule_stored_retained m final base record:
 RuleOwned m base->RuleStored m base record->WorkReady final 71->
 U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0))->
 WorkPrefix m final 71(readWord m(tier0 71)(W 0))->RuleOwned final base/\RuleStored final base record.
Proof.
 intros[Ready Block]Stored FinalReady Growth Prefix;split.
 - split;[exact FinalReady|eapply work_block_header_growth;[exact Block|exact Growth]].
 - intros index Bound;destruct(Stored index Bound)as[Read Range];split;[|exact Range].
   rewrite Prefix;[exact Read|].
   assert(Index:U(W(Z.of_nat index))<U(W 3)).
   { rewrite rule_index_word by exact Bound;change(U(W 3))with 3;lia. }
   exact(proj1(proj2(work_block_address m 71 base(W 3)(W(Z.of_nat index))Ready Block Index))).
Qed.
End AguaLFrontInductiveRuleLifetime.
Print Assumptions AguaLFrontInductiveRuleLifetime.rule_stored_retained.
