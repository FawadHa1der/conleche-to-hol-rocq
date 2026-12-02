(** Every actual stored-rule call contributes its ordered note effects,
    with the source loop's returned count passed to the next rule. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistRulesGo AguaLHoistRuleKeys AguaLHoistPairTrace
 AguaLHoistDirectWords AguaLHoistKeyGroups AguaLHoistNotesFold AguaLHoistNoteEffect AguaLHoistWalkNotesState.
Import ListNotations X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistRulesGo AguaLHoistRuleKeys AguaLHoistPairTrace
 AguaLHoistDirectWords AguaLHoistNotesFold AguaLHoistNoteEffect AguaLHoistWalkNotesState.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistRulesNotes.
Theorem trace p names levels lists graph nameTable current index target stack base bound cursor count m finalCount final
 (Trace:RulesRun p "hoist_walk" current index target stack base bound cursor count m finalCount final):
 (forall fuel,WalkNotesSound p fuel names levels lists graph nameTable)->
 (forall fuel args start values after,invoke p(exec p fuel)"hoist_walk" args start=Ok(values,after)->HoistFrame(heap start)(heap after))->
 forall keys expressions table seen accumulated,
 U cursor<=U bound->Z.of_nat(List.length keys)=U bound-U cursor->
 RuleKeys m base cursor keys->Forall2(FrontExprMeaning names levels lists graph)keys expressions->
 Ready graph nameTable table seen m->
 exists finalTable finalSeen words added,
 Ready graph nameTable finalTable finalSeen final/\
 AguaLHoistHandleModel.Runs names graph seen accumulated keys finalSeen(accumulated++added)/\
 Forall2(Decodes names)words added/\
 Effect nameTable index current target stack words count m finalCount final/\HoistFrame m final.
Proof.
 intros Sound Frame;induction Trace as[cursor count m Done|cursor count m fuel start values after finalCount final More Heap Call Trace IH].
 - intros keys expressions table seen accumulated Bound Length Keys Meanings State.
   assert(Empty:keys=[])by(destruct keys;[reflexivity|cbn[List.length]in Length;rewrite Nat2Z.inj_succ in Length;lia]).
   subst keys;exists table,seen,[],[];rewrite app_nil_r;split;[exact State|split;[constructor|split;[constructor|split]]].
   + apply AguaLHoistNoteEffect.empty.
   + apply AguaLHoistFrame.refl.
 - intros keys expressions table seen accumulated Bound Length Keys Meanings State.
   destruct keys as[|key rest];[cbn[List.length]in Length;lia|].
   destruct Keys as[Head Tail];inversion_clear Meanings as[|k expression ks remaining Meaning Remaining].
   assert(StartReady:Ready graph nameTable table seen(heap start))by(rewrite Heap;exact State).
   rewrite Head in Call.
   destruct(Sound fuel key expression start index current target stack count(W 4000000000)values after table seen accumulated Meaning StartReady Call)
   as[afterTable[afterSeen[firstWords[firstNames[After[Run[FirstDecoded[Values FirstMemory]]]]]]]].
   assert(FirstEffect:Effect nameTable index current target stack firstWords count m(walkCount values)(heap after)).
   { unfold Effect;rewrite <-Heap;split;[rewrite Values;reflexivity|exact FirstMemory]. }
   pose proof(Frame fuel _ start values after Call)as Step;rewrite Heap in Step.
   pose proof(AguaLHoistRuleKeys.frame m(heap after)base rest Step(add cursor(W 1))Tail)as TailAfter.
   assert(Next:U(add cursor(W 1))=U cursor+1).
   { rewrite add_unsigned;change((U cursor+1)mod wordModulus=U cursor+1);apply Z.mod_small;pose proof(U_range cursor);pose proof(U_range bound);lia. }
   assert(NextBound:U(add cursor(W 1))<=U bound)by(rewrite Next;lia).
   assert(NextLength:Z.of_nat(List.length rest)=U bound-U(add cursor(W 1))).
   { rewrite Next;cbn[List.length]in Length;rewrite Nat2Z.inj_succ in Length;lia. }
   destruct(IH rest remaining afterTable afterSeen(accumulated++firstNames)NextBound NextLength TailAfter Remaining After)
   as[finalTable[finalSeen[restWords[restNames[Final[Runs[RestDecoded[RestEffect FinalFrame]]]]]]]].
   exists finalTable,finalSeen,(firstWords++restWords),(firstNames++restNames);split;[exact Final|split].
   + rewrite app_assoc;eapply AguaLHoistHandleModel.next;[exact Run|exact Runs].
   + split;[apply AguaLHoistKeyGroups.relation_append;assumption|split].
     * eapply AguaLHoistNoteEffect.append;[exact FirstEffect|exact RestEffect].
     * exact(AguaLHoistFrame.trans _ _ _ Step FinalFrame).
Qed.
End AguaLHoistRulesNotes.
Print Assumptions AguaLHoistRulesNotes.trace.
