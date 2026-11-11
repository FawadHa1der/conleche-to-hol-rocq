(** A block carrier depends only on its parameter prefix. The constructor
    result guard is transported along with the dependent field telescope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple HoleMono HoleFrame TupleTower IndexedCtor CtorReturn BoundedTelescopeFrames.
Import ListNotations.
Unset Implicit Arguments.
Module BoundedBlockFrames.
Module BF:=BoundedTelescopeFrames.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Module IC:=IndexedConstructors.
Section Frames.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma result_read:forall es n rho rho',
  (forall e,In e es->looseBVarsBounded n e=true)->BF.Agree n rho rho'->
  map(interp cval env phi rho)es=map(interp cval env phi rho')es.
Proof. intros;apply map_ext_in;intros e he;eapply interp_bounded_ext;eauto. Qed.
Lemma fibre:forall fss ess n,
  (forall fs,In fs fss->BF.Bounded n fs)->
  (forall j,j<length fss->forall e,In e(nth j ess[])->looseBVarsBounded(n+length(nth j fss[]))e=true)->
  forall w u rho rho' t,BF.Agree n rho rho'->
  IC.blockFibre C M H cval env phi w u rho fss ess t=IC.blockFibre C M H cval env phi w u rho' fss ess t.
Proof.
  intros fss ess n fields results w u rho rho' t agree.
  assert(fits:forall j fs xs,nth_error fss j=Some fs->
    HM.SpineFit cval env phi rho fs xs<->HM.SpineFit cval env phi rho' fs xs).
  { intros j fs xs hj;exact(BF.fitted C M H cval env phi fs n(fields fs(nth_error_In _ _ hj))rho rho' agree xs). }
  assert(value:forall j fs xs,nth_error fss j=Some fs->length xs=length fs->
    IC.indexValue C M H cval env phi u(HM.consList xs rho)(nth j ess[])=
    IC.indexValue C M H cval env phi u(HM.consList xs rho')(nth j ess[])).
  { intros j fs xs hj len;unfold IC.indexValue;f_equal.
    apply(result_read _ (n+length xs));[|apply BF.cons_agree;exact agree].
    intros e he;rewrite len,<-(nth_error_nth _ _ [] hj).
    apply(results j);[apply nth_error_Some;rewrite hj;discriminate|exact he]. }
  apply(P.ext H);intro z;rewrite !(IC.blockFibre_members C M H).
  split;intros[j[fs[xs[hj[hfit[hresult hz]]]]]];exists j,fs,xs;split;[exact hj| |exact hj|];split.
  - apply(proj1(fits j fs xs hj));exact hfit.
  - split;[|exact hz];rewrite <-(value j fs xs hj(ConstructorReturnReading.spineFit_length V ST cval env phi fs rho xs hfit));exact hresult.
  - apply(proj2(fits j fs xs hj));exact hfit.
  - split;[|exact hz];rewrite(value j fs xs hj(ConstructorReturnReading.spineFit_length V ST cval env phi fs rho' xs hfit));exact hresult.
Qed.
Variables(np k w:nat)(u:nat->nat)(ids:nat->list Expr)(fields results:nat->list(list Expr)).
Hypothesis index_scope:forall m,m<k->BF.Bounded np(ids m).
Hypothesis field_scope:forall m,m<k->forall fs,In fs(fields m)->BF.Bounded(np+k)fs.
Hypothesis result_scope:forall m,m<k->forall j,j<length(fields m)->forall e,In e(nth j(results m)[])->
  looseBVarsBounded(np+k+length(nth j(fields m)[]))e=true.
Variables(rho rho':nat->V).
Hypothesis agree:BF.Agree np rho rho'.
Local Abbreviation indices:=(HF.indices C M H cval env phi u ids rho).
Local Abbreviation indices':=(HF.indices C M H cval env phi u ids rho').
Local Abbreviation frame:=(HF.frame C M H cval env phi k u ids rho).
Local Abbreviation frame':=(HF.frame C M H cval env phi k u ids rho').
Local Abbreviation carrier:=(IC.carrier C M H cval env phi w k u indices frame fields results).
Local Abbreviation carrier':=(IC.carrier C M H cval env phi w k u indices' frame' fields results).
Theorem indices_equal:forall m,m<k->indices m=indices' m.
Proof. intros m hm;apply(BF.tower C M H cval env phi(ids m)np(index_scope m hm));exact agree. Qed.
Theorem frames_agree:forall X Y,(forall m,m<k->X m=Y m)->BF.Agree(np+k)(frame X)(frame' Y).
Proof.
  intros X Y same i hi;unfold HF.frame;destruct(i<?k)eqn:hk.
  - apply Nat.ltb_lt in hk;unfold HF.holeVal;apply(BF.hole C M H cval env phi(ids(k-1-i))np).
    + apply index_scope;lia.
    + exact agree.
    + intro xs;rewrite same by lia;reflexivity.
  - apply Nat.ltb_ge in hk;apply agree;lia.
Qed.
Theorem operator_equal:forall X m,m<k->
  IC.operator C M H cval env phi w u indices frame fields results X m=
  IC.operator C M H cval env phi w u indices' frame' fields results X m.
Proof.
  intros X m hm;unfold IC.operator;rewrite(indices_equal m hm);apply(Families.famOf_congr C M H);intros t ht.
  eapply fibre with(n:=np+k);[exact(field_scope m hm)|exact(result_scope m hm)|].
  apply frames_agree;intros;reflexivity.
Qed.
Theorem carrier_equal:forall m,m<k->carrier m=carrier' m.
Proof.
  apply(Tuples.lfpTuple_congr C M H);[exact indices_equal|].
  intros X hx m hm;exact(operator_equal X m hm).
Qed.
Theorem carrier_frames:BF.Agree(np+k)(frame carrier)(frame' carrier').
Proof. apply frames_agree;exact carrier_equal. Qed.
End Frames.
End BoundedBlockFrames.
Print Assumptions BoundedBlockFrames.carrier_frames.
