(** Full source ViewAgrees preservation by an actually accepted commitOk:
    constant lookups and ungated projection-table lookups both agree. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceIndexDelta SourceDeferredBase SourceDeferredSlots SourceDeferredAgreement SourceDeferredBatch.
Import ListNotations SourceDeferredBase.
Unset Implicit Arguments.
Module SourceDeferredView.
Record Agrees hash B slots fe:Prop:=mkAgrees{
 constants:SourceDeferredAgreement.Constants hash B slots fe;
 raw:forall n,findTable hash B slots(SourceIndex.visibleBelow fe)n=SourceIndex.rawTable fe n}.
Theorem initial hash B slots:Agrees hash B slots(SourceIndex.make Env_empty).
Proof. constructor;[apply SourceDeferredAgreement.initial|intro n;rewrite zero_table;reflexivity]. Qed.
Lemma last_found n Q:forall t,lastTable n Q=Some t->In t Q/\pt_structName t=n.
Proof.
 induction Q as[|q Q IH];intros t Found;[discriminate|].
 cbn[lastTable]in Found;destruct(lastTable n Q)as[x|]eqn:Tail.
 - injection Found;intro;subst x;destruct(IH t eq_refl)as[Member Name];split;[right;exact Member|exact Name].
 - destruct(Name_eqb(pt_structName q)n)eqn:Name;[|discriminate];injection Found;intro;subst q.
   apply Name_eqb_eq in Name;split;[left;reflexivity|exact Name].
Qed.
Lemma absent L Q n:(forall t,In t Q->exists ci,In ci L/\ci_name ci=pt_structName t)->
 SourceDeferredBatch.names L n=false->lastTable n Q=None.
Proof.
 intros Belongs Missing;destruct(lastTable n Q)as[t|]eqn:Found;[|reflexivity].
 destruct(last_found n Q t Found)as[Member Name];destruct(Belongs t Member)as[ci[InCi Same]].
 assert(Present:SourceDeferredBatch.names L n=true).
 {apply existsb_exists;exists ci;split;[exact InCi|apply Name_eqb_eq;congruence]. }
 congruence.
Qed.
Theorem commit hash B slots fe L Q:BaseInj hash B->SourceIndexBelow.Below fe->Agrees hash B slots fe->
 SourceDeferredSlots.commitOk hash B slots(SourceIndex.visibleBelow fe)L Q=true->
 Agrees hash B slots(SourceIndexDelta.pushDelta L Q fe).
Proof.
 intros Injective Below[Constants Raw]Commit.
 destruct(SourceDeferredSlots.committed hash B slots(SourceIndex.visibleBelow fe)L Q Commit)as[Slots Belongs].
 constructor.
 - intro n;unfold SourceIndexDelta.pushDelta;rewrite SourceIndexDelta.tables_counter,SourceIndexDelta.tables_find.
   exact(SourceDeferredBatch.constants hash B slots Q L fe Injective Below Constants Slots n).
 - intro n;rewrite SourceIndexDelta.delta_counter,SourceIndexDelta.delta_raw,
     (SourceDeferredBatch.raw_tables hash B slots Q L(SourceIndex.visibleBelow fe)Injective Slots n).
   destruct(SourceDeferredBatch.names L n)eqn:Named.
   + rewrite<-(Raw n),(SourceDeferredBatch.prior_hidden hash B slots Q L(SourceIndex.visibleBelow fe)n Slots Named).
     destruct(lastTable n Q);reflexivity.
   + rewrite(absent L Q n Belongs Named);exact(Raw n).
Qed.
Definition workerTable hash B slots v n:=match find hash B slots v n with None=>None|Some _=>findTable hash B slots v n end.
Theorem gated hash B slots fe:Agrees hash B slots fe->forall n,
 workerTable hash B slots(SourceIndex.visibleBelow fe)n=SourceIndex.findTable fe n.
Proof.
 intros[Constants Raw]n;unfold workerTable,SourceIndex.findTable;rewrite(Constants n);destruct(SourceIndex.find fe n);[exact(Raw n)|reflexivity].
Qed.
End SourceDeferredView.
Print Assumptions SourceDeferredView.commit.
Print Assumptions SourceDeferredView.gated.
