(** Exact ordered effects of the actual optional recursor-rule traversal. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaExprMeaningExtension
 AguaLHoistFrame AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistRuleKeys AguaLHoistBlockCode
 AguaLHoistRulePartSemantics AguaLHoistDirectWords AguaLHoistNoteEffect AguaLHoistPairTrace.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaExprMeaningExtension
 AguaLHoistFrame AguaLHoistExecutionState AguaLHoistRuleKeys AguaLHoistBlockCode AguaLHoistRulePartSemantics
 AguaLHoistDirectWords AguaLHoistNoteEffect AguaLHoistPairTrace.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistRulePartNotes.
Definition RulesNotesSound p rulesName names levels lists graph nameTable:=
 forall fuel current index target stack count base bound cursor s values final keys expressions table seen accumulated,
 U cursor<=U bound->Z.of_nat(List.length keys)=U bound-U cursor->RuleKeys(heap s)base cursor keys->
 Forall2(FrontExprMeaning names levels lists graph)keys expressions->Ready graph nameTable table seen(heap s)->
 invoke p(exec p fuel)rulesName[current;index;target;stack;count;base;bound;cursor]s=Ok(values,final)->
 exists finalTable finalSeen words added,
 Ready graph nameTable finalTable finalSeen(heap final)/\
 AguaLHoistHandleModel.Runs names graph seen accumulated keys finalSeen(accumulated++added)/\
 Forall2(Decodes names)words added/\
 Effect nameTable index current target stack words count(heap s)(walkCount values)(heap final)/\HoistFrame(heap s)(heap final).
Theorem trace p rulesName names levels lists graph nameTable current index target stack pointer count m finalCount final:
 RulesNotesSound p rulesName names levels lists graph nameTable->
 RulePart p rulesName current index target stack pointer count m finalCount final->
 forall keys expressions table seen accumulated,RulesKeys m pointer keys->
 Forall2(FrontExprMeaning names levels lists graph)keys expressions->Ready graph nameTable table seen m->
 exists finalTable finalSeen words added,
 Ready graph nameTable finalTable finalSeen final/\
 AguaLHoistHandleModel.Runs names graph seen accumulated keys finalSeen(accumulated++added)/\
 Forall2(Decodes names)words added/\
 Effect nameTable index current target stack words count m finalCount final/\HoistFrame m final.
Proof.
 intros Sound Part;destruct Part as[count m Tag|count m fuel start returned after Tag Heap Call];
 intros keys expressions table seen accumulated Keys Meanings State;unfold RulesKeys in Keys;rewrite Tag in Keys.
 - subst keys;exists table,seen,[],[];rewrite app_nil_r;split;[exact State|split;[constructor|split;[constructor|split]]].
   + apply AguaLHoistNoteEffect.empty.
   + apply AguaLHoistFrame.refl.
 - destruct Keys as[Length Keys].
   assert(StartReady:Ready graph nameTable table seen(heap start))by(rewrite Heap;exact State).
   assert(StartKeys:RuleKeys(heap start)(readWord m(tier0 68)(add pointer(W 7)))(W 0)keys)by(rewrite Heap;exact Keys).
   destruct(Sound fuel current index target stack count(readWord m(tier0 68)(add pointer(W 7)))
    (readWord m(tier0 68)(add pointer(W 8)))(W 0)start returned after keys expressions table seen accumulated
    ltac:(change(U(W 0))with 0;exact(proj1(U_range _)))
    ltac:(rewrite <-Length;change(U(W 0))with 0;lia)StartKeys Meanings StartReady Call)
    as[finalTable[finalSeen[words[added[Final[Runs[Decoded[Notes Frame]]]]]]]].
   exists finalTable,finalSeen,words,added;split;[exact Final|split;[exact Runs|split;[exact Decoded|]]].
   rewrite <-Heap;exact(conj Notes Frame).
Qed.
End AguaLHoistRulePartNotes.
Print Assumptions AguaLHoistRulePartNotes.trace.
