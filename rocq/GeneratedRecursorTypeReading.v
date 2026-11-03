(** Exact interpretation of classGenRecTy. Its generated parameter/motive/
    minor prefix, opened indices, major domain, and selected motive are
    retained explicitly; the conclusion is the actual generated signature. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity BlockRecursor
  OpenSyntaxFacts OpenTyping FlatPosMono FlatTeleAcc HoleMono HoleFrame U4Slots FieldInvariants CtorReturn DeclaredCrestReading
  FlatFieldTelescope RecursiveHypothesis RecursiveSlotModel GeneratedMotiveReading GeneratedPrefixReading GeneratedIHReading TelescopeFunctionReading RecordedFieldReading.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedRecursorTypeReading.
Import BlockInstallation BlockPositivity BlockRecursors OpenSyntaxFacts OpenTyping FlatPositivityMono.
Lemma fields_append:forall fs gs dep,
  FlatTelescopeAccessibility.readFields dep(fs++gs)=FlatTelescopeAccessibility.readFields dep fs++FlatTelescopeAccessibility.readFields(dep+length fs)gs.
Proof.
  induction fs;intros gs dep;cbn[List.app FlatTelescopeAccessibility.readFields length];[rewrite Nat.add_0_r;reflexivity|].
  rewrite IHfs;replace(S dep+length fs)with(dep+S(length fs))by lia;reflexivity.
Qed.
Lemma scoped_append:forall fs gs dep,ConstructorU4Slots.FieldsScoped dep fs->ConstructorU4Slots.FieldsScoped(dep+length fs)gs->
  ConstructorU4Slots.FieldsScoped dep(fs++gs).
Proof. induction fs;intros gs dep hf hg;cbn[List.app ConstructorU4Slots.FieldsScoped]in *;[rewrite Nat.add_0_r in hg;exact hg|split;[tauto|apply IHfs;[tauto|replace(S dep+length fs)with(dep+S(length fs))by lia;exact hg]]]. Qed.
Theorem generated_parts:forall g c ty,classGenRecTy g c=Some ty->exists ifs major,
  genMajor g c(length(genPrefix g))=Some(ifs,major) /\
  ty=closeTelescope(genPrefix g++map fvarTypeD ifs++[major])0
    (mkAppN(motVar g c)(ifs++[EFVar(length(genPrefix g)+length ifs)major])).
Proof.
  intros g c ty hr;unfold classGenRecTy in hr;destruct(genMajor _ _ _)as[[ifs major]|]eqn:ho;try discriminate;inversion hr;subst;exists ifs,major;auto.
Qed.
Lemma openers_scope:forall n e dep fvs leaf,openPisAtFvars n e dep=Some(fvs,leaf)->Forall(Scoped(dep+n))fvs.
Proof.
  intros n e dep fvs leaf ho;destruct(openPisAtFvars_vars _ _ _ _ _ ho)as[hlen hvars].
  apply Forall_forall;intros fv hf;apply In_nth_error in hf as[i hi];destruct(hvars i fv hi)as[ty ->].
  assert(i<length fvs)by(apply nth_error_Some;rewrite hi;discriminate);split;cbn[fvarRange bvarBound];lia.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma piArgs_append:forall fs gs rho leaf,
  RecursiveHypothesis.piArgs C M H cval env phi rho(fs++gs)leaf=
  RecursiveHypothesis.piArgs C M H cval env phi rho fs
    (fun xs=>RecursiveHypothesis.piArgs C M H cval env phi(HoleMonotonicity.consList xs rho)gs(fun ys=>leaf(xs++ys))).
Proof.
  induction fs;intros gs rho leaf;[reflexivity|cbn[List.app RecursiveHypothesis.piArgs];apply piV_congr;intros x hx;apply IHfs].
Qed.
Lemma openers_after_major:forall n e dep fvs leaf,openPisAtFvars n e dep=Some(fvs,leaf)->forall ys rho v,length ys=n->
  map(fun a=>interp cval env phi(push v(HoleMonotonicity.consList ys rho))(readAt(dep+n+1)a))fvs=ys.
Proof.
  intros n e dep fvs leaf ho ys rho v hlen.
  transitivity(map(fun a=>interp cval env phi(HoleMonotonicity.consList ys rho)(readAt(dep+n)a))fvs).
  - apply map_ext_in;intros a ha;pose proof(GeneratedIHReading.old_read C M H cval env phi a(dep+n)
      ltac:(eapply Forall_forall;[exact(openers_scope _ _ _ _ _ ho)|exact ha])[v](HoleMonotonicity.consList ys rho))as he.
    exact he.
  - exact(GeneratedIHReading.openers_read C M H cval env phi n e dep fvs leaf ho ys rho hlen).
Qed.
Theorem body_read:forall g c s dep n e fvs leaf major,
  motiveSlot(mkClassRead(genSlots g)[])c=Some s->genNumParams g+s<dep->
  openPisAtFvars n e dep=Some(fvs,leaf)->forall values ys rho v,length values=dep->length ys=n->
  interp cval env phi(push v(HoleMonotonicity.consList ys(HoleMonotonicity.consList values rho)))
    (readAt(dep+n+1)(mkAppN(motVar g c)(fvs++[EFVar(dep+length fvs)major])))=
  SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(ys++[v]).
Proof.
  intros g c s dep n e fvs leaf major hs hbound ho values ys rho v hv hy.
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ ho))as hlen.
  unfold readAt;rewrite closeN_mkAppN,SpineModel.interp_apps,!map_app;cbn[map];rewrite ?map_map.
  pose proof(GeneratedPrefixReading.motive_value C M H cval env phi g c s hs values(ys++[v])rho ltac:(lia))as hm.
  rewrite length_app in hm;cbn[length]in hm;rewrite hv,hy in hm.
  rewrite <-(FlatFieldTelescope.consList_append V ys[v](HoleMonotonicity.consList values rho))in hm;cbn[HoleMonotonicity.consList]in hm.
  replace(dep+(n+1))with(dep+n+1)in hm by lia.
  unfold ST,readAt in hm;unfold ST;rewrite hm.
  pose proof(openers_after_major n e dep fvs leaf ho ys(HoleMonotonicity.consList values rho)v hy)as hvars.
  unfold ST,readAt in hvars;rewrite hvars;cbn[closeN interp].
  replace(0+(dep+n+1-1-(dep+length fvs)))with 0 by lia;reflexivity.
Qed.
Theorem signature_read:forall g c s ty,classGenRecTy g c=Some ty->
  motiveSlot(mkClassRead(genSlots g)[])c=Some s->genNumParams g+s<length(genPrefix g)->
  ConstructorU4Slots.FieldsScoped 0(genPrefix g)->
  (forall tail,instPisWith(majorArgs(nth c(genClasses g)defaultMajor))(nth c(genFormerTys g)defaultExpr)=Some tail->Scoped(length(genPrefix g))tail)->
  (forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped(length(genPrefix g))a)->
  exists ifs major,genMajor g c(length(genPrefix g))=Some(ifs,major) /\ forall rho,
  interp cval env phi rho ty=
  RecursiveHypothesis.piArgs C M H cval env phi rho(FlatTelescopeAccessibility.readFields 0(genPrefix g))
    (fun values=>RecursiveHypothesis.piArgs C M H cval env phi(HoleMonotonicity.consList values rho)
      (FlatTelescopeAccessibility.readFields(length(genPrefix g))(map fvarTypeD ifs))
      (fun ys=>piV(interp cval env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList values rho))
        (readAt(length(genPrefix g)+length ifs)major))
        (fun v=>SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))(ys++[v])))).
Proof.
  intros g c s ty ht hs hpos hpre htail hparams.
  destruct(generated_parts g c ty ht)as[ifs[major[hg ->]]].
  destruct(GeneratedMotiveReading.genMajor_scoped g c(length(genPrefix g))ifs major hg htail hparams)as[hifs hmajor].
  destruct(GeneratedMotiveReading.genMajor_parts _ _ _ _ _ hg)as[tail[leaf[hinst[ho hmaj]]]].
  pose proof(proj1(openPisAtFvars_vars _ _ _ _ _ ho))as hlen;rewrite <-hlen in ho.
  assert(hfields:ConstructorU4Slots.FieldsScoped 0(genPrefix g++map fvarTypeD ifs++[major])).
  { apply scoped_append;[exact hpre|cbn[Nat.add];apply scoped_append;[exact hifs|rewrite length_map;split;[exact hmajor|exact I]]]. }
  assert(hbody:Scoped(length(genPrefix g)+length ifs+1)
    (mkAppN(motVar g c)(ifs++[EFVar(length(genPrefix g)+length ifs)major]))).
  { apply RecordedFieldReading.apps_scope.
    - unfold motVar,slotVar;rewrite hs;split;cbn[fvarRange bvarBound];lia.
    - apply Forall_forall;intros e he;apply in_app_iff in he as[he|he].
      + pose proof(openers_scope _ _ _ _ _ ho)as hh;apply Forall_forall with(x:=e)in hh;[destruct hh;split;lia|exact he].
      + destruct he as[<-|[]];split;cbn[fvarRange bvarBound];lia. }
  exists ifs,major;split;[exact hg|intro rho].
  pose proof(TelescopeFunctionReading.closePi_read C M H cval env phi _ 0
    (mkAppN(motVar g c)(ifs++[EFVar(length(genPrefix g)+length ifs)major]))hfields
    ltac:(rewrite !length_app,length_map;cbn[length];destruct hbody;lia)rho)as he.
  unfold readAt in he at 1;rewrite DeclaredConstructorReading.closeN_no_free in he.
  2:{ pose proof(ConstructorU4Slots.closeTelescope_fvarRange _ 0
      (mkAppN(motVar g c)(ifs++[EFVar(length(genPrefix g)+length ifs)major]))hfields
      ltac:(rewrite !length_app,length_map;cbn[length];destruct hbody;lia));lia. }
  unfold ST in he;unfold ST;rewrite he;rewrite !fields_append,!piArgs_append;cbn[Nat.add].
  apply(RecursiveSlotModel.types_congr C M H cval env phi);intros values hv.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hv)as hvlen;
    rewrite ConstructorFieldInvariants.readFields_length in hvlen.
  rewrite piArgs_append.
  apply(RecursiveSlotModel.types_congr C M H cval env phi);intros ys hy.
  pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hy)as hylen;
    rewrite ConstructorFieldInvariants.readFields_length,length_map in hylen.
  rewrite length_map;cbn[FlatTelescopeAccessibility.readFields RecursiveHypothesis.piArgs];apply piV_congr;intros v hvm.
  rewrite !length_app,length_map;cbn[length];
    rewrite <-(FlatFieldTelescope.consList_append V values(ys++[v])rho),<-(FlatFieldTelescope.consList_append V ys[v](HoleMonotonicity.consList values rho));
    cbn[HoleMonotonicity.consList].
  replace(length(genPrefix g)+(length ifs+1))with(length(genPrefix g)+length ifs+1)by lia.
  exact(body_read g c s(length(genPrefix g))(length ifs)tail ifs leaf major hs hpos ho values ys rho v hvlen hylen).
Qed.
End Reading.
End GeneratedRecursorTypeReading.
Print Assumptions GeneratedRecursorTypeReading.body_read.
Print Assumptions GeneratedRecursorTypeReading.signature_read.
