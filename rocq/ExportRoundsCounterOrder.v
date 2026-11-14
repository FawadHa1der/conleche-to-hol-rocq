(** Increasing source windows: counters locate every bound index uniquely. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ExportRoundsCounters ExportRoundsZeroLookup ExportRoundsRecordKeys.
Import ListNotations ScanTypes ExportRoundsCounters.
Unset Implicit Arguments.
Module ExportRoundsCounterOrder.
Inductive Tb:=N|L|E.
Definition atTable c table:=match table with N=>names c|L=>levels c|E=>expressions c end.
Definition wt table:=match table with N=>ExportRoundsZeroLookup.NameTable|L=>ExportRoundsZeroLookup.LevelTable|E=>ExportRoundsZeroLookup.ExprTable end.
Definition idAt table record:=ExportRoundsRecordKeys.idAt(wt table)record.
Definition ctrAt c records p:=stepAll c(firstn p records).
Lemma step_at c record table:atTable(step c record)table=match idAt table record with Some i=>S i|None=>atTable c table end.
Proof. destruct record,table;reflexivity. Qed.
Lemma fits_at c record:fits c record=true<->forall table i,idAt table record=Some i->atTable c table<=i.
Proof.
 split.
 - destruct record;cbn[fits];intro Fit;try apply Nat.leb_le in Fit;intros [] i' Found;cbn[idAt wt ExportRoundsRecordKeys.idAt]in Found;try discriminate;inversion Found;subst;exact Fit.
 - intro Fit;destruct record;cbn[fits];try reflexivity;apply Nat.leb_le.
   + exact(Fit N i eq_refl).
   + exact(Fit L i eq_refl).
   + exact(Fit E i eq_refl).
Qed.
Lemma le_at a b:Le a b->forall t,atTable a t<=atTable b t.
Proof. intros[A[B C]][];assumption. Qed.
Lemma stepAll_append left:forall c right,stepAll c(left++right)=stepAll(stepAll c left)right.
Proof. induction left as[|r rs IH];intros c right;cbn[stepAll app];[reflexivity|apply IH]. Qed.
Lemma take_next A(records:list A)p r:nth_error records p=Some r->firstn(S p)records=firstn p records++[r].
Proof.
 revert records;induction p as[|p IH];intros[|x xs]Found;cbn[nth_error]in Found;try discriminate.
 - inversion Found;reflexivity.
 - cbn[firstn app];f_equal;apply IH;exact Found.
Qed.
Lemma ctr_next c records p r:nth_error records p=Some r->ctrAt c records(S p)=step(ctrAt c records p)r.
Proof. intro Found;unfold ctrAt;rewrite(take_next LineRec records p r Found),stepAll_append;reflexivity. Qed.
Lemma inc_at records:forall c p r,Increasing c records->nth_error records p=Some r->fits(ctrAt c records p)r=true.
Proof.
 induction records as[|x xs IH];intros c[|p]r Inc Found;cbn[nth_error]in Found;try discriminate.
 - inversion Found;subst r;destruct Inc as[Fit Tail];exact Fit.
 - destruct Inc as[Fit Tail];apply IH;assumption.
Qed.
Lemma mono_one records:forall c,Increasing c records->forall p t,atTable(ctrAt c records p)t<=atTable(ctrAt c records(S p))t.
Proof.
 induction records as[|r rs IH];intros c Inc[|p]t;cbn[ctrAt firstn stepAll];try lia.
 - destruct Inc as[Fit Tail];apply le_at;apply step_monotone;exact Fit.
 - destruct Inc as[Fit Tail];apply IH;exact Tail.
Qed.
Theorem monotone c records:Increasing c records->forall p q,p<=q->forall t,atTable(ctrAt c records p)t<=atTable(ctrAt c records q)t.
Proof.
 intros Inc p q Before;induction Before;intro t;[lia|].
 pose proof(IHBefore t);pose proof(mono_one records c Inc m t);lia.
Qed.
Theorem ge_start c records:Increasing c records->forall p t,atTable c t<=atTable(ctrAt c records p)t.
Proof. intros Inc p t;exact(monotone c records Inc 0 p ltac:(lia)t). Qed.
Theorem binding c records p r t i:Increasing c records->nth_error records p=Some r->idAt t r=Some i->
 atTable(ctrAt c records p)t<=i/\atTable(ctrAt c records(S p))t=S i.
Proof.
 intros Inc Found Id;split.
 - apply(fits_at(ctrAt c records p)r);[apply inc_at;assumption|exact Id].
 - rewrite(ctr_next c records p r Found),step_at,Id;reflexivity.
Qed.
Theorem before c records p q r t j:Increasing c records->nth_error records q=Some r->idAt t r=Some j->
 j<atTable(ctrAt c records p)t->q<p.
Proof.
 intros Inc Found Id Bound;destruct(Nat.lt_ge_cases q p);[exact H|].
 pose proof(monotone c records Inc p q H t);pose proof(binding c records q r t j Inc Found Id);lia.
Qed.
Theorem unique c records p q r s t j:Increasing c records->nth_error records p=Some r->nth_error records q=Some s->
 idAt t r=Some j->idAt t s=Some j->p=q.
Proof.
 intros Inc RFound SFound Rj Sj;destruct(binding c records p r t j Inc RFound Rj)as[Rp Rs].
 destruct(binding c records q s t j Inc SFound Sj)as[Qp Qs].
 destruct(Nat.lt_trichotomy p q)as[Before|[Equal|After]];[|exact Equal|].
 - pose proof(monotone c records Inc(S p)q ltac:(lia)t);lia.
 - pose proof(monotone c records Inc(S q)p ltac:(lia)t);lia.
Qed.
End ExportRoundsCounterOrder.
Print Assumptions ExportRoundsCounterOrder.unique.
