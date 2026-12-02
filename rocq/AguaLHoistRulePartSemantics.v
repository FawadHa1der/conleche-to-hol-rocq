(** The concrete recursor tag and stored count derive whether the member
    contributes zero RHS calls or the complete actual rule traversal. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaExprMeaningExtension
 AguaLHoistFrame AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistRuleKeys AguaLHoistBlockCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaExprMeaningExtension
 AguaLHoistFrame AguaLHoistExecutionState AguaLHoistRuleKeys AguaLHoistBlockCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistRulePartSemantics.
Definition RulesSound p rulesName names levels lists graph nameTable:=
 forall fuel current index target stack count base bound cursor s values final keys expressions table seen accumulated,
 U cursor<=U bound->Z.of_nat(List.length keys)=U bound-U cursor->RuleKeys(heap s)base cursor keys->
 Forall2(FrontExprMeaning names levels lists graph)keys expressions->Ready graph nameTable table seen(heap s)->
 invoke p(exec p fuel)rulesName[current;index;target;stack;count;base;bound;cursor]s=Ok(values,final)->
 exists finalTable finalSeen finalNames,Ready graph nameTable finalTable finalSeen(heap final)/\
 AguaLHoistHandleModel.Runs names graph seen accumulated keys finalSeen finalNames/\HoistFrame(heap s)(heap final).
Definition RulesKeys m pointer keys:=if X64Words.eqb(readWord m(tier0 68)pointer)(W 5)then
 U(readWord m(tier0 68)(add pointer(W 8)))=Z.of_nat(List.length keys)/\RuleKeys m(readWord m(tier0 68)(add pointer(W 7)))(W 0)keys
 else keys=[].
Theorem trace p rulesName names levels lists graph nameTable current index target stack pointer count m finalCount final:
 RulesSound p rulesName names levels lists graph nameTable->
 RulePart p rulesName current index target stack pointer count m finalCount final->
 forall keys expressions table seen accumulated,RulesKeys m pointer keys->
 Forall2(FrontExprMeaning names levels lists graph)keys expressions->Ready graph nameTable table seen m->
 exists finalTable finalSeen finalNames,Ready graph nameTable finalTable finalSeen final/\
 AguaLHoistHandleModel.Runs names graph seen accumulated keys finalSeen finalNames/\HoistFrame m final.
Proof.
 intros Sound Part;destruct Part as[count m Tag|count m fuel start returned after Tag Heap Call];
 intros keys expressions table seen accumulated Keys Meanings State;unfold RulesKeys in Keys;rewrite Tag in Keys.
 - subst keys;exists table,seen,accumulated;split;[exact State|split;[constructor|apply AguaLHoistFrame.refl]].
 - destruct Keys as[Length Keys].
   assert(StartReady:Ready graph nameTable table seen(heap start))by(rewrite Heap;exact State).
   assert(StartKeys:RuleKeys(heap start)(readWord m(tier0 68)(add pointer(W 7)))(W 0)keys)by(rewrite Heap;exact Keys).
   destruct(Sound fuel current index target stack count(readWord m(tier0 68)(add pointer(W 7)))
    (readWord m(tier0 68)(add pointer(W 8)))(W 0)start returned after keys expressions table seen accumulated
    ltac:(change(U(W 0))with 0;exact(proj1(U_range _)))
    ltac:(rewrite <-Length;change(U(W 0))with 0;lia)StartKeys Meanings StartReady Call)
    as[finalTable[finalSeen[finalNames[Final[Runs Frame]]]]].
   exists finalTable,finalSeen,finalNames;split;[exact Final|split;[exact Runs|rewrite <-Heap;exact Frame]].
Qed.
End AguaLHoistRulePartSemantics.
Print Assumptions AguaLHoistRulePartSemantics.trace.
