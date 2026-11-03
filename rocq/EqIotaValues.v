(** Computation of the exact stored Eq.rec rule from the primitive equality
    tower, including the typed argument domains recovered from its spine. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge EqModel Syntax Denotes Semantics
  BasisSyntax Frontend Kernel KernelMonotone SpineModel EqInterpretation.
Import ListNotations.
Unset Implicit Arguments.
Module EqIotaValues.
Module B:=BasisSyntax.
Module E:=EqValues.
Definition rhs:=match B.eqRecStored with CIRec _ _ _ (r::_)=>rr_rhs r|_=>EBVar 0 end.
Lemma rhs_checked : exists T,inferType 200 EqInterpretation.recBase [] rhs=Some T.
Proof. eexists;vm_compute;reflexivity. Qed.
Section Values.
Context {V : Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition tower u v:=lamV(typeU u)(fun A=>lamV A(fun a=>
  lamV(@E.eqMotiveSpace V C M H v A a)(fun motive=>
    lamV(app(app motive a)pt)(fun r=>r)))).
Definition towerTy u v:=piV(typeU u)(fun A=>piV A(fun a=>
  piV(@E.eqMotiveSpace V C M H v A a)(fun motive=>
    piV(app(app motive a)pt)(fun _=>app(app motive a)pt)))).
Lemma tower_mem : forall u v,tower u v ∈ˢ towerTy u v.
Proof.
  intros u v;unfold tower,towerTy.
  apply(@lamV_mem V ST);[intros A hA|intros;apply IsTy_piV].
  apply(@lamV_mem V ST);[intros a ha|intros;apply IsTy_piV].
  apply(@lamV_mem V ST);[intros motive hm|intros;apply IsTy_piV].
  apply(@lamV_mem V ST);[intros r hr;exact hr|].
  intros r hr;apply(@IsTy_of_mem_typeU V ST v).
  exact(@E.eqMotive_apply V C M H v A a motive a pt hm ha(pt_mem_eqv_refl a)).
Qed.
Lemma tower_app : forall u v A a motive r,
  A ∈ˢ typeU u ->a ∈ˢ A ->motive ∈ˢ @E.eqMotiveSpace V C M H v A a ->
  r ∈ˢ app(app motive a)pt ->SpineModel.apps(tower u v)[A;a;motive;r]=r.
Proof.
  intros u v A a motive r hA ha hm hr;cbn[SpineModel.apps];unfold tower.
  rewrite(@app_lamV V ST _ _ _ hA),(@app_lamV V ST _ _ _ ha),
    (@app_lamV V ST _ _ _ hm),(@app_lamV V ST _ _ _ hr);reflexivity.
Qed.
Lemma tower_slots : forall u v A a motive r,
  A ∈ˢ typeU u ->a ∈ˢ A ->motive ∈ˢ @E.eqMotiveSpace V C M H v A a ->
  r ∈ˢ app(app motive a)pt ->SpineModel.Slots(tower u v)[A;a;motive;r].
Proof.
  intros u v A a motive r hA ha hm hr.
  pose proof(tower_mem u v)as hf;unfold towerTy in hf.
  pose proof(@app_mem_piV V ST _ _ _ _ hf hA)as hf1.
  pose proof(@app_mem_piV V ST _ _ _ _ hf1 ha)as hf2.
  pose proof(@app_mem_piV V ST _ _ _ _ hf2 hm)as hf3.
  eapply SpineModel.slots_cons_piV;[exact hf|exact hA|apply IsTy_typeU|].
  eapply SpineModel.slots_cons_piV;[exact hf1|exact ha|eapply IsTy_of_mem_typeU;exact hA|].
  eapply SpineModel.slots_cons_piV;[exact hf2|exact hm|apply IsTy_piV|].
  eapply SpineModel.slots_cons_piV;[exact hf3|exact hr| |constructor].
  apply(@IsTy_of_mem_typeU V ST v).
  exact(@E.eqMotive_apply V C M H v A a motive a pt hm ha(pt_mem_eqv_refl a)).
Qed.
Lemma domains : forall u v A a motive r b t,
  SpineModel.Slots(@E.eqRecV V C M H u v)[A;a;motive;r;b;t] ->
  SpineModel.apps(@E.eqRecV V C M H u v)[A;a;motive;r;b;t]<>pt ->
  A ∈ˢ typeU u /\ a ∈ˢ A /\ motive ∈ˢ @E.eqMotiveSpace V C M H v A a /\
    r ∈ˢ app(app motive a)pt /\ b ∈ˢ A /\ t ∈ˢ eqv a b.
Proof.
  intros u v A a motive r b t hs hn;pose proof(@E.eqRecV_mem V C M H u v)as hf.
  unfold E.eqRecType in hf.
  destruct(@SpineModel.slots_typed_cons V ST _ _ _ _ _ hs hn hf)as[hA[s1[t1 n1]]].
  destruct(@SpineModel.slots_typed_cons V ST _ _ _ _ _ s1 n1 t1)as[ha[s2[t2 n2]]].
  destruct(@SpineModel.slots_typed_cons V ST _ _ _ _ _ s2 n2 t2)as[hm[s3[t3 n3]]].
  destruct(@SpineModel.slots_typed_cons V ST _ _ _ _ _ s3 n3 t3)as[hr[s4[t4 n4]]].
  destruct(@SpineModel.slots_typed_cons V ST _ _ _ _ _ s4 n4 t4)as[hb[s5[t5 n5]]].
  destruct(@SpineModel.slots_typed_cons V ST _ _ _ _ _ s5 n5 t5)as[ht _].
  exact(conj hA(conj ha(conj hm(conj hr(conj hb ht))))).
Qed.
Variable(env:Env)(m:EnvModel env).
Hypothesis find_eq:Env_find env eqName=Some B.eqRaw.
Hypothesis find_refl:Env_find env eqReflName=Some B.eqReflRaw.
Hypothesis val_eq:forall psi,em_cval m eqName psi=@E.eqV V C M H(psi uParamName).
Hypothesis val_refl:forall psi,em_cval m eqReflName psi=pt.
Lemma rhs_wd : forall phi rho,WellDenoted(em_cval m)env phi rho rhs.
Proof.
  intros phi rho;destruct rhs_checked as[T ht].
  assert(hi:EnvIncludes EqInterpretation.recBase env).
  { apply EnvIncludes_of_members;intros ci[<-|[<-|[]]];assumption. }
  pose proof(infer_env_mono EqInterpretation.recBase env hi [] rhs T(inferType_sound 200 _ [] rhs T ht))as hd.
  exact(proj1(infer_sound env m phi [] rhs T hd rho I)).
Qed.
Lemma rhs_interp : forall phi rho,interp(em_cval m)env phi rho rhs=tower(phi uParamName)(phi B.u1Name).
Proof.
  intros phi rho;cbn[rhs B.eqRecStored B.eqRecRaw B.rule rr_rhs B.eqRecMotive B.eqRecMinor
    B.ap3 B.ap2 B.u B.u1 interp push Level_eval].
  rewrite find_eq,find_refl,!val_eq,val_refl.
  cbn[B.eqRaw B.eqReflRaw toConstantVal cv_lparams].
  unfold tower;apply(@lamV_congr V ST);intros A hA.
  apply(@lamV_congr V ST);intros a ha.
  assert(hmot:piV A(fun b=>piV(app(app(app(@E.eqV V C M H(phi uParamName))A)a)b)
    (fun _=>typeU(phi B.u1Name)))=@E.eqMotiveSpace V C M H(phi B.u1Name)A a).
  { unfold E.eqMotiveSpace;apply(@piV_congr V ST);intros b hb.
    f_equal;exact(@E.eqV_app V C M H(phi uParamName)A a b hA ha hb). }
  change(Level_substFn phi[uParamName][B.u]uParamName)with(phi uParamName).
  rewrite hmot;apply(@lamV_congr V ST);intros motive hm;rewrite !app_pt;reflexivity.
Qed.
End Values.
End EqIotaValues.
Print Assumptions EqIotaValues.rhs_interp.
Print Assumptions EqIotaValues.domains.
