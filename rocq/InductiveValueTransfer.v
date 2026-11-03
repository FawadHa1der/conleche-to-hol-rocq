(** Derived set-valued inductive constructions depend only on the readings
    of their actual fields and indices. This transfers them across named
    environment assignments without rebuilding or postulating a model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Syntax Denotes Semantics
  HoleMono HoleFrame TupleTower IndexedCtor InductiveValues.
Import ListNotations.
Unset Implicit Arguments.
Module InductiveValueTransfer.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Local Notation "x ∈ y":=(P.mem C x y)(at level 50).
Variables(cval cval':Name->(Name->nat)->V)(env env':Env)(phi phi':Name->nat).
Definition ReadsEq e:=forall rho,interp cval env phi rho e=interp cval' env' phi' rho e.
Definition FieldsEq fs:=forall e,In e fs->ReadsEq e.
Definition FrameEq(rho rho':nat->V):=forall i,rho i=rho' i.
Lemma frameEq_push:forall rho rho',FrameEq rho rho'->forall x,FrameEq(push x rho)(push x rho').
Proof. intros rho rho' he x[|i];[reflexivity|apply he]. Qed.
Lemma readsEq_frame:forall e,ReadsEq e->forall rho rho',FrameEq rho rho'->
  interp cval env phi rho e=interp cval' env' phi' rho' e.
Proof. intros e he rho rho' hr;rewrite he;apply interp_ext;exact hr. Qed.
Theorem spineFit_transfer:forall fs,FieldsEq fs->forall xs rho rho',FrameEq rho rho' ->
  (HoleMonotonicity.SpineFit cval env phi rho fs xs <-> HoleMonotonicity.SpineFit cval' env' phi' rho' fs xs).
Proof.
  induction fs as[|a fs ih];intros he[|x xs]rho rho' hr;cbn[HoleMonotonicity.SpineFit];try tauto.
  rewrite(readsEq_frame a(he a(or_introl eq_refl))rho rho' hr).
  rewrite(ih(fun e h=>he e(or_intror h))xs(push x rho)(push x rho')(frameEq_push rho rho' hr x));tauto.
Qed.
Theorem holeFam_transfer:forall fs,FieldsEq fs->forall rho rho' g g',FrameEq rho rho'->
  (forall xs,g xs=g' xs)->MemberHoleFrames.holeFam C M H cval env phi rho fs g=MemberHoleFrames.holeFam C M H cval' env' phi' rho' fs g'.
Proof.
  induction fs as[|a fs ih];intros he rho rho' g g' hr hg;[apply hg|].
  cbn[MemberHoleFrames.holeFam];pose proof(readsEq_frame a(he a(or_introl eq_refl))rho rho' hr)as hread;unfold ST in hread;rewrite hread;apply lamV_congr;intros x hx.
  apply ih;[intros e h;apply he;right;exact h|apply frameEq_push;exact hr|intro xs;apply hg].
Qed.
Theorem towerSet_transfer:forall fs,FieldsEq fs->forall rho rho' iw,FrameEq rho rho'->
  TupleTowers.towerSet C M iw(TupleTowers.teleOfFields C M H cval env phi rho fs)=
  TupleTowers.towerSet C M iw(TupleTowers.teleOfFields C M H cval' env' phi' rho' fs).
Proof.
  intros fs he rho rho' iw hr;apply(P.ext H);intro z;rewrite !(TupleTowers.towerSet_members C M H);split;intros[xs[hxs hz]];exists xs;split;[|exact hz| |exact hz].
  - apply TupleTowers.fitsS_fields;apply(proj1(spineFit_transfer fs he xs rho rho' hr));apply TupleTowers.fitsS_fields;exact hxs.
  - apply TupleTowers.fitsS_fields;apply(proj2(spineFit_transfer fs he xs rho rho' hr));apply TupleTowers.fitsS_fields;exact hxs.
Qed.
Lemma consList_frameEq:forall xs rho rho',FrameEq rho rho'->FrameEq(HoleMonotonicity.consList xs rho)(HoleMonotonicity.consList xs rho').
Proof. induction xs;intros rho rho' hr;[exact hr|apply IHxs;apply frameEq_push;exact hr]. Qed.
Theorem indexValue_transfer:forall es,FieldsEq es->forall rho rho' iw,FrameEq rho rho' ->
  IndexedConstructors.indexValue C M H cval env phi iw rho es=IndexedConstructors.indexValue C M H cval' env' phi' iw rho' es.
Proof. intros es he rho rho' iw hr;unfold IndexedConstructors.indexValue;f_equal;apply map_ext_in;intros e hi;apply readsEq_frame;[apply he;exact hi|exact hr]. Qed.
Theorem blockFibre_transfer:forall fss ess,
  (forall fs,In fs fss->FieldsEq fs)->(forall j,FieldsEq(nth j ess []))->
  forall w iw rho rho' idx,FrameEq rho rho' ->
  IndexedConstructors.blockFibre C M H cval env phi w iw rho fss ess idx=IndexedConstructors.blockFibre C M H cval' env' phi' w iw rho' fss ess idx.
Proof.
  intros fss ess hfs hes w iw rho rho' idx hr;apply(P.ext H);intro z;rewrite !(IndexedConstructors.blockFibre_members C M H).
  split;intros[j[fs[xs[hj[hfit[hidx hz]]]]]];exists j,fs,xs;split;[exact hj| |exact hj|];split.
  - apply(proj1(spineFit_transfer fs(hfs fs(nth_error_In fss j hj))xs rho rho' hr));exact hfit.
  - split;[|exact hz];rewrite <-(indexValue_transfer(nth j ess[])(hes j)(HoleMonotonicity.consList xs rho)(HoleMonotonicity.consList xs rho')iw(consList_frameEq xs rho rho' hr));exact hidx.
  - apply(proj2(spineFit_transfer fs(hfs fs(nth_error_In fss j hj))xs rho rho' hr));exact hfit.
  - split;[|exact hz];rewrite(indexValue_transfer(nth j ess[])(hes j)(HoleMonotonicity.consList xs rho)(HoleMonotonicity.consList xs rho')iw(consList_frameEq xs rho rho' hr));exact hidx.
Qed.
Variables(w k:nat)(u u':nat->nat)(ids:nat->list Expr)(params:nat->V)(fields results:nat->list(list Expr)).
Hypothesis index_levels:forall m,m<k->u m=u' m.
Hypothesis index_reads:forall m,m<k->FieldsEq(ids m).
Hypothesis field_reads:forall m,m<k->forall fs,In fs(fields m)->FieldsEq fs.
Hypothesis result_reads:forall m,m<k->forall j,FieldsEq(nth j(results m)[]).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation indices':=(MemberHoleFrames.indices C M H cval' env' phi' u' ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation frame':=(MemberHoleFrames.frame C M H cval' env' phi' k u' ids params).
Local Abbreviation op:=(IndexedConstructors.operator C M H cval env phi w u indices frame fields results).
Local Abbreviation op':=(IndexedConstructors.operator C M H cval' env' phi' w u' indices' frame' fields results).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame fields results).
Local Abbreviation carrier':=(IndexedConstructors.carrier C M H cval' env' phi' w k u' indices' frame' fields results).
Theorem indices_transfer:forall m,m<k->indices m=indices' m.
Proof. intros m hm;unfold MemberHoleFrames.indices;rewrite <-(index_levels m hm);apply towerSet_transfer;[apply index_reads;exact hm|intro i;reflexivity]. Qed.
Theorem frame_transfer:forall x y,(forall m,m<k->x m=y m)->FrameEq(frame x)(frame' y).
Proof.
  intros x y he i;unfold MemberHoleFrames.frame;destruct(i <? k)eqn:hi;[apply Nat.ltb_lt in hi|reflexivity].
  unfold MemberHoleFrames.holeVal;apply holeFam_transfer;[apply index_reads;lia|intro j;reflexivity|intro xs;rewrite he,index_levels by lia;reflexivity].
Qed.
Theorem operator_transfer:forall x m,m<k->op x m=op' x m.
Proof.
  intros x m hm;unfold IndexedConstructors.operator;rewrite(indices_transfer m hm);apply(Families.famOf_congr C M H);intros idx hi.
  rewrite <-(index_levels m hm);apply blockFibre_transfer;[apply field_reads;exact hm|apply result_reads;exact hm|apply frame_transfer;intros;reflexivity].
Qed.
Theorem carrier_transfer:forall m,m<k->carrier m=carrier' m.
Proof.
  intros m hm;apply(Tuples.lfpTuple_congr C M H w k indices indices' op op');[apply indices_transfer|intros x hx n hn;apply operator_transfer;exact hn|exact hm].
Qed.
Theorem former_transfer:forall m,m<k->
  MemberHoleFrames.holeVal C M H cval env phi u ids params carrier m=MemberHoleFrames.holeVal C M H cval' env' phi' u' ids params carrier' m.
Proof.
  intros m hm;unfold MemberHoleFrames.holeVal;apply holeFam_transfer;[apply index_reads;exact hm|intro i;reflexivity|intro xs;rewrite carrier_transfer,index_levels by exact hm;reflexivity].
Qed.
Theorem constructor_transfer:forall m j,m<k->j<length(fields m)->
  InductiveValues.constructorValue C M H cval env phi w k u indices frame fields results m j=
  InductiveValues.constructorValue C M H cval' env' phi' w k u' indices' frame' fields results m j.
Proof.
  intros m j hm hj;unfold InductiveValues.constructorValue;apply holeFam_transfer.
  - apply(field_reads m hm);apply nth_In;exact hj.
  - apply frame_transfer;apply carrier_transfer.
  - intro xs;reflexivity.
Qed.
End Transfer.
End InductiveValueTransfer.
Print Assumptions InductiveValueTransfer.constructor_transfer.
