(** Applying an argument of the actual generated motive type yields a
    type in the declared elimination universe. The telescope and major
    expression are recovered from genMajor/motiveTy, including their
    stored former parameters and actual opened index variables. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc U4Slots
  InductiveValues OpenTelescopeReading RecordedFieldReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMotiveReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Theorem genMajor_parts:forall g c d fvs major,genMajor g c d=Some(fvs,major)->exists tail leaf,
  instPisWith(majorArgs(nth c(genClasses g)defaultMajor))(nth c(genFormerTys g)defaultExpr)=Some tail /\
  openPisAtFvars(majorNumIndices(nth c(genClasses g)defaultMajor))tail d=Some(fvs,leaf) /\
  major=mkAppN(EConst(majorInd(nth c(genClasses g)defaultMajor))(majorLevels(nth c(genClasses g)defaultMajor)))
    (majorArgs(nth c(genClasses g)defaultMajor)++fvs).
Proof.
  intros g c d fvs major hr;unfold genMajor in hr;destruct(instPisWith _ _)as[tail|]eqn:ht;try discriminate;
    cbn[optionBind]in hr;destruct(openPisAtFvars _ _ _)as[[vs leaf]|]eqn:ho;try discriminate;inversion hr;subst.
  exists tail,leaf;repeat split;assumption||reflexivity.
Qed.
Theorem genMajor_scoped:forall g c d fvs major,genMajor g c d=Some(fvs,major)->
  (forall tail,instPisWith(majorArgs(nth c(genClasses g)defaultMajor))(nth c(genFormerTys g)defaultExpr)=Some tail->Scoped d tail)->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped d a)->
  ConstructorU4Slots.FieldsScoped d(map fvarTypeD fvs) /\ Scoped(d+length fvs)major.
Proof.
  intros g c d fvs major hr htail hparams;destruct(genMajor_parts _ _ _ _ _ hr)as[tail[leaf[ht[ho ->]]]].
  destruct(OpenTelescopeReading.fields_scoped _ _ _ _ _ ho(htail tail ht))as[hlen[hfields hleaf]];split;[exact hfields|].
  apply RecordedFieldReading.apps_scope;[split;cbn[fvarRange bvarBound];lia|].
  apply Forall_forall;intros a ha;apply in_app_iff in ha as[ha|ha].
  - destruct(hparams a ha);split;lia.
  - apply In_nth_error in ha as[i hi];destruct(proj2(openPisAtFvars_vars _ _ _ _ _ ho)i a hi)as[ty ->].
    assert(i<length fvs)by(apply nth_error_Some;rewrite hi;discriminate);split;cbn[fvarRange bvarBound];lia.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma piFields_apply:forall fs rho leaf f,f ∈ˢ InductiveValues.piFields C M H cval env phi rho fs leaf->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho fs xs->SpineModel.apps f xs ∈ˢ leaf(HoleMonotonicity.consList xs rho).
Proof.
  induction fs as[|a fs ih];intros rho leaf f hf[|x xs]hx;cbn[HoleMonotonicity.SpineFit]in hx;try contradiction;[exact hf|].
  destruct hx as[hx hxs];cbn[HoleMonotonicity.consList SpineModel.apps];apply ih;[|exact hxs].
  exact(@app_mem_piV V ST _ f x _ hf hx).
Qed.
Theorem motive_apply:forall fs dep major elim,
  ConstructorU4Slots.FieldsScoped dep fs->fvarRange major<=dep+length fs->forall rho motive,
  motive ∈ˢ interp cval env phi rho(readAt dep(closeTelescope fs dep(EForall major(ESort elim))))->
  forall xs,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep fs)xs->forall v,
  v ∈ˢ interp cval env phi(HoleMonotonicity.consList xs rho)(readAt(dep+length fs)major)->
  SpineModel.apps motive(xs++[v]) ∈ˢ typeU(Level_eval phi elim).
Proof.
  intros fs dep major elim hfs hm rho motive hmot xs hx v hv.
  rewrite ConstructorU4Slots.closeN_telescope in hmot by(exact hfs||cbn[fvarRange];lia).
  unfold ST in hmot;rewrite <-InductiveValues.piFields_interp in hmot.
  pose proof(piFields_apply(FlatTelescopeAccessibility.readFields dep fs)rho
    (fun sigma=>interp cval env phi sigma(readAt(dep+length fs)(EForall major(ESort elim))))motive hmot xs hx)as ht.
  rewrite SpineModel.apps_append;cbn[SpineModel.apps].
  exact(@app_mem_piV V ST _ (SpineModel.apps motive xs)v(fun _=>typeU(Level_eval phi elim))ht hv).
Qed.
Theorem generated_motive_apply:forall g c dep ty,motiveTy g c dep=Some ty->
  (forall tail,instPisWith(majorArgs(nth c(genClasses g)defaultMajor))(nth c(genFormerTys g)defaultExpr)=Some tail->Scoped dep tail)->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a)->
  exists fvs major,genMajor g c dep=Some(fvs,major) /\ forall rho motive,
  motive ∈ˢ interp cval env phi rho(readAt dep ty)->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs))xs->forall v,
  v ∈ˢ interp cval env phi(HoleMonotonicity.consList xs rho)(readAt(dep+length fvs)major)->
  SpineModel.apps motive(xs++[v]) ∈ˢ typeU(Level_eval phi(genElim g)).
Proof.
  intros g c dep ty hr htail hparams;unfold motiveTy in hr;destruct(genMajor g c dep)as[[fvs major]|]eqn:hg;try discriminate;
    inversion hr;subst ty.
  destruct(genMajor_scoped g c dep fvs major hg htail hparams)as[hfs[hm hb]].
  exists fvs,major;split;[reflexivity|];intros rho motive hmot xs hxs v hv.
  apply(motive_apply(map fvarTypeD fvs)dep major(genElim g)hfs ltac:(rewrite length_map;exact hm)rho motive hmot xs hxs v).
  rewrite length_map;exact hv.
Qed.
End Reading.
End GeneratedMotiveReading.
Print Assumptions GeneratedMotiveReading.generated_motive_apply.
