(** An input-sized bound completes the actual record model. Progress and
    numeric-call budgets are derived from the exact readers; no termination
    or per-iteration certificate is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSourceSubVal
 AguaLFrontSourceMemberView AguaLFrontSubRecordBody AguaLFrontSubRecordLoop AguaLFrontSubRecordUnique
 AguaLFrontSubRecordClose AguaLFrontSourceRecordProgress AguaLFrontSourceRecordStepTotal.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSourceSubVal
 AguaLFrontSourceMemberView AguaLFrontSubRecordBody AguaLFrontSubRecordLoop AguaLFrontSubRecordUnique
 AguaLFrontSubRecordClose AguaLFrontSourceRecordProgress AguaLFrontSourceRecordStepTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecordTotal.
Local Opaque word byte U W subValSource subBodyModel.
Theorem sub_record_source_complete fuel s m i want:
 heap s=m ->locals s 3%nat=W(Z.of_nat i) ->locals s 4%nat=W(Z.of_nat(wantCode want)) ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 (List.length(frontInput m)-i<fuel)%nat ->
 exists values t,subRecordFuel fuel(subValSource m)s=Some(values,t).
Proof.
 revert s i want;induction fuel as[|fuel IH];intros s i want Heap Cursor Want Size Index Enough;[lia|].
 destruct(sub_body_source_complete fuel s m i want Heap Cursor Want Size Index ltac:(lia))as[q[t Body]].
 cbn[subRecordFuel];rewrite Body;destruct q.
 - destruct(sub_body_source_progress fuel s m i want t Heap Cursor Want Size Index Body)
   as[endpoint[Bounds[Next[NextWant[NextHeap[Kind Required]]]]]].
   apply(IH t endpoint false NextHeap Next NextWant Size).
   + assert(Length:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply length_map);lia.
   + lia.
 - exfalso;exact(sub_body_not_broke fuel(subValSource m)s Broke t Body eq_refl).
 - eauto.
Qed.
Definition recordLoopValue m s:=match subRecordFuel(Datatypes.S(List.length(frontInput m)))(subValSource m)s with
 |Some(values,_)=>values|None=>subRecordError end.
Theorem sub_record_source_value fuel s m i want values t:
 heap s=m ->locals s 3%nat=W(Z.of_nat i) ->locals s 4%nat=W(Z.of_nat(wantCode want)) ->
 Z.of_nat(List.length(bytes m 243))<wordModulus ->Z.of_nat i<wordModulus ->
 subRecordFuel fuel(subValSource m)s=Some(values,t) ->values=recordLoopValue m s.
Proof.
 intros Heap Cursor Want Size Index Run.
 destruct(sub_record_source_complete(Datatypes.S(List.length(frontInput m)))s m i want
 Heap Cursor Want Size Index ltac:(lia))as[canonical[last Complete]].
 pose proof(sub_record_unique _ _ _ _ _ _ Run Complete)as Same;injection Same as Values Last.
 unfold recordLoopValue;rewrite Complete;exact Values.
Qed.
End AguaLFrontSourceRecordTotal.
Print Assumptions AguaLFrontSourceRecordTotal.sub_record_source_complete.
Print Assumptions AguaLFrontSourceRecordTotal.sub_record_source_value.
