(** Actual member types and recursor rules compose ordered note writes and
    exact counters across the permanent inductive-block vector. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistHandleModel AguaLHoistKeyGroups AguaLHoistMemberKeys
 AguaLHoistBlockCode AguaLHoistBlockKeys AguaLHoistRulePartSemantics
 AguaLHoistDirectWords AguaLHoistNoteEffect AguaLHoistWalkNotesState AguaLHoistRulePartNotes AguaLHoistPairTrace.
Import ListNotations X64Words AguaL AguaLArenaExprMeaningExtension AguaLHoistFrame
 AguaLHoistExecutionState AguaLHoistKeyGroups AguaLHoistMemberKeys AguaLHoistBlockCode AguaLHoistBlockKeys AguaLHoistRulePartSemantics
 AguaLHoistDirectWords AguaLHoistNoteEffect AguaLHoistWalkNotesState AguaLHoistRulePartNotes AguaLHoistPairTrace.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBlockNotes.
Theorem trace p rulesName names levels lists graph nameTable current index target stack base bound cursor count m finalCount final
 (Trace:BlockRun p "hoist_walk" rulesName current index target stack base bound cursor count m finalCount final):
 (forall fuel,WalkNotesSound p fuel names levels lists graph nameTable)->
 (forall fuel args start values after,invoke p(exec p fuel)"hoist_walk" args start=Ok(values,after)->HoistFrame(heap start)(heap after))->
 RulesNotesSound p rulesName names levels lists graph nameTable->
 forall groups expressions table seen accumulated,
 U cursor<=U bound->Z.of_nat(List.length groups)=U bound-U cursor->BlockKeys m base cursor groups->
 Forall2(Forall2(FrontExprMeaning names levels lists graph))groups expressions->Ready graph nameTable table seen m->
 exists finalTable finalSeen words added,Ready graph nameTable finalTable finalSeen final/\
 AguaLHoistHandleModel.Runs names graph seen accumulated(List.concat groups)finalSeen(accumulated++added)/\
 Forall2(Decodes names)words added/\
 Effect nameTable index current target stack words count m finalCount final/\HoistFrame m final.
Proof.
 intros Sound Frame RuleSound;induction Trace as[cursor count m Done|cursor count m fuel start returned afterType afterCount afterRules finalCount final More Heap Call Part Trace IH].
 - intros groups expressions table seen accumulated Bound Length Keys Meanings State.
   assert(Empty:groups=[])by(destruct groups;[reflexivity|cbn[List.length]in Length;rewrite Nat2Z.inj_succ in Length;lia]).
   subst groups;exists table,seen,[],[];rewrite app_nil_r;split;[exact State|split;[constructor|split;[constructor|split]]].
   + apply AguaLHoistNoteEffect.empty.
   + apply AguaLHoistFrame.refl.
 - intros groups expressions table seen accumulated Bound Length Keys Meanings State.
   destruct groups as[|keys groups];[cbn[List.length]in Length;lia|].
   destruct Keys as[Member Remaining].
   inversion_clear Meanings as[|group expressionGroup gs expressionGroups HeadMeans TailMeans].
   destruct Member as[ruleKeys[Keys RuleFields]];subst keys.
   inversion_clear HeadMeans as[|key expression ks ruleExpressions TypeMeaning RuleMeanings].
   assert(StartReady:Ready graph nameTable table seen(heap start))by(rewrite Heap;exact State).
   destruct(Sound fuel(memberType m(blockPointer m base cursor))expression start index current target stack count(W 4000000000)
    returned afterType table seen accumulated TypeMeaning StartReady Call)
    as[typeTable[typeSeen[typeWords[typeNames[TypeReady[TypeRun[TypeDecoded[TypeValues TypeMemory]]]]]]]].
   assert(TypeEffect:Effect nameTable index current target stack typeWords count m(walkCount returned)(heap afterType)).
   { unfold Effect;rewrite <-Heap;split;[rewrite TypeValues;reflexivity|exact TypeMemory]. }
   pose proof(Frame fuel _ start returned afterType Call)as TypeFrame;rewrite Heap in TypeFrame.
   assert(MemberBefore:MemberKeys m(blockPointer m base cursor)(memberType m(blockPointer m base cursor)::ruleKeys)).
   { exists ruleKeys;split;[reflexivity|exact RuleFields]. }
   destruct(AguaLHoistMemberKeys.frame m(heap afterType)(blockPointer m base cursor)_ TypeFrame MemberBefore)
    as[afterKeys[KeyEquality AfterFields]].
   injection KeyEquality as KeyHead KeyTail;subst afterKeys.
   destruct(AguaLHoistRulePartNotes.trace p rulesName names levels lists graph nameTable current index target stack
    (blockPointer m base cursor)(AguaLHoistPairTrace.AguaLHoistPairTrace.walkCount returned)(heap afterType)afterCount afterRules RuleSound Part
    ruleKeys ruleExpressions typeTable typeSeen(accumulated++typeNames)AfterFields RuleMeanings TypeReady)
    as[rulesTable[rulesSeen[rulesWords[rulesNames[RulesReady[RulesRun[RulesDecoded[RulesEffect RulesFrame]]]]]]]].
   pose proof(AguaLHoistFrame.trans _ _ _ TypeFrame RulesFrame)as MemberFrame.
   pose proof(AguaLHoistBlockKeys.frame m afterRules base groups MemberFrame(add cursor(W 1))Remaining)as RemainingAfter.
   assert(Next:U(add cursor(W 1))=U cursor+1).
   { rewrite add_unsigned;change((U cursor+1)mod wordModulus=U cursor+1);apply Z.mod_small;pose proof(U_range cursor);pose proof(U_range bound);lia. }
   assert(NextBound:U(add cursor(W 1))<=U bound)by(rewrite Next;lia).
   assert(NextLength:Z.of_nat(List.length groups)=U bound-U(add cursor(W 1))).
   { rewrite Next;cbn[List.length]in Length;rewrite Nat2Z.inj_succ in Length;lia. }
   destruct(IH groups expressionGroups rulesTable rulesSeen((accumulated++typeNames)++rulesNames)NextBound NextLength RemainingAfter TailMeans RulesReady)
    as[finalTable[finalSeen[tailWords[tailNames[Final[Runs[TailDecoded[TailEffect FinalFrame]]]]]]]].
   exists finalTable,finalSeen,(typeWords++rulesWords++tailWords),(typeNames++rulesNames++tailNames);split;[exact Final|split].
   + rewrite !app_assoc;cbn[List.concat];eapply runs_append;[eapply AguaLHoistHandleModel.next;[exact TypeRun|exact RulesRun]|exact Runs].
   + split;[apply relation_append;[exact TypeDecoded|apply relation_append;assumption]|split].
     * eapply AguaLHoistNoteEffect.append;[exact TypeEffect|].
       eapply AguaLHoistNoteEffect.append;[exact RulesEffect|exact TailEffect].
     * exact(AguaLHoistFrame.trans _ _ _ MemberFrame FinalFrame).
Qed.
End AguaLHoistBlockNotes.
Print Assumptions AguaLHoistBlockNotes.trace.
