(** Successful original rule stores expose all eleven words. The field-count
    load reads the unchanged scratch arena after the first permanent write. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentConstants AguaLFrontInductiveRuleInstallCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLFrontIdGet
 AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentConstants AguaLFrontInductiveRuleInstallCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleInstallStores.
Local Opaque U W add ld64 set64 bound.
Theorem ind_rule_stores p k s signal final:
 step p k indRuleStores s=Ok(signal,final)->
 signal=Returned[W 0]/\final=AguaL.State(permanentWords(heap s)(locals s 0)0
 (indRuleWords(locals s 2)(readWord(heap s)(tier0 71)(add(locals s 1)(W 1)))(locals s 3)))(locals s).
Proof.
 intro Run;unfold indRuleStores,indRuleLast in Run.
 cbn[permanentConstants permanentIndex step evalArgs evalE evalBin bind heap locals setHeap]in Run.
 destruct(bound(locals s 0)(words(heap s)(tier0 68)))eqn:First;cbn[bind heap locals setHeap evalE evalBin evalArgs step]in Run;[|discriminate].
 destruct(ld64(set64(heap s)(tier0 68)(locals s 0)(locals s 2))(tier0 71)(add(locals s 1)(W 1)))as[fields|error]eqn:Fields;
 cbn[bind heap locals setHeap evalE evalBin evalArgs step]in Run;[|discriminate].
 repeat match type of Run with context[if ?b then _ else _]=>destruct b eqn:?;cbn[bind heap locals setHeap evalE evalBin evalArgs step]in Run;try discriminate end.
 pose proof(front_id_ld64 _ _ _ _ Fields)as FieldWord;rewrite read_word_set64_other in FieldWord by discriminate.
 injection Run as <- <-;rewrite FieldWord;split;reflexivity.
Qed.
End AguaLFrontInductiveRuleInstallStores.
Print Assumptions AguaLFrontInductiveRuleInstallStores.ind_rule_stores.
