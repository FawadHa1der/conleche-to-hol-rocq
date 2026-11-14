(** State invariants for the actual list object-parser loop, on both outcomes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes Scan ScanStringValidity.
Import ListNotations ScanTypes ScanStringValidity.
Unset Implicit Arguments.
Module ScanObjectInvariant.
Definition stepGood{S}(P:S->Prop)(s:Scan.LoopStep(Scan.ObjState S)S):Prop:=match s with
 |Scan.Finished r=>good P r|Scan.Continue _ st=>P(Scan.objValue st)end.
Definition fieldsGood{S}(P:S->Prop)(fields:Key->option(Scan.Slot S)):=
 forall key slot,fields key=Some slot->forall input st,P st->good P(Scan.slotRead slot input st).
Lemma step S(P:S->Prop)fields required:fieldsGood P fields->
 forall input st,P(Scan.objValue st)->stepGood P(Scan.objectStep fields required input st).
Proof.
 intros Slots[|c rest][want seen value]V;[exact I|].
 cbn[Scan.objectStep];destruct(Scan.isWs c);[exact V|].
 destruct(c=?125).
 - destruct(want&&negb(seen=?0));[exact I|].
   destruct(negb(Nat.land seen required=?required));[exact I|exact V].
 - destruct(c=?44).
   + destruct want;[exact I|exact V].
   + destruct(c=?34);[|exact I];destruct(negb want);[exact I|].
     destruct(Scan.naiveKeyBody rest)as[[key tail]|];[|exact I].
     destruct(Scan.naiveValue tail)as[input|];[|exact I].
     destruct(fields(Scan.keyOf key))as[slot|]eqn:F;[|exact I].
     destruct(negb(Nat.land seen(Scan.slotMask slot)=?0));[exact I|].
     pose proof(Slots _ _ F input value V)as G.
     destruct(Scan.slotRead slot input value);exact G.
Qed.
Lemma evaluation S(P:S->Prop)fields required input st result:
 fieldsGood P fields->Scan.LoopEval(Scan.objectStep fields required)input st result->
 P(Scan.objValue st)->good P result.
Proof.
 intros Slots Run;induction Run;intro V.
 - pose proof(step S P fields required Slots l st V)as G;rewrite H in G;exact G.
 - apply IHRun;pose proof(step S P fields required Slots l st V)as G;rewrite H in G;exact G.
 - exact I.
Qed.
Theorem object S A(P:S->Prop)(Q:A->Prop)fields required initial finish input:
 fieldsGood P fields->P initial->(forall st,P st->Q(finish st))->
 good Q(Scan.naiveObject fields required initial finish input).
Proof.
 intros Slots Initial Final;destruct input as[|c rest];[exact I|].
 do 123(destruct c as[|c];[exact I|]);destruct c;[|exact I].
 cbn[Scan.naiveObject];eapply map_preserve with(P:=P);[|exact Final].
 eapply evaluation;[exact Slots|apply Scan.run_correct|exact Initial].
Qed.
Lemma slot_preserves S A(P:S->Prop)mask(scan:Bytes->NRes A)put:
 (forall x st,P st->P(put x st))->forall input st,P st->
 good P(Scan.slotRead(Scan.slotOf mask scan put)input st).
Proof.
 intros Put input st V;unfold Scan.slotOf;cbn[Scan.slotRead].
 apply mapped;intro x;apply Put;assumption.
Qed.
Lemma slot_establishes S A(P:S->Prop)(Q:A->Prop)mask(scan:Bytes->NRes A)put:
 (forall input,good Q(scan input))->(forall x st,Q x->P(put x st))->
 forall input st,good P(Scan.slotRead(Scan.slotOf mask scan put)input st).
Proof.
 intros Read Put input st;unfold Scan.slotOf;cbn[Scan.slotRead].
 eapply map_preserve with(P:=Q);[apply Read|intros x H;apply Put;assumption].
Qed.
End ScanObjectInvariant.
Print Assumptions ScanObjectInvariant.object.
