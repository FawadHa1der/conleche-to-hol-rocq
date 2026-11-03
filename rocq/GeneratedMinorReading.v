(** The selected prefix minor has the actual source-generated minor type.
    Its decomposition preserves the ordered IH type list, result indices,
    and named constructor application used in the motive conclusion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono HoleMono FlatTeleAcc U4Slots
  InductiveValues GeneratedSlotList MinorSlotFacts GeneratedMotiveReading GeneratedPrefixValues.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedMinorReading.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Definition ihType g x d fvs ws l:=
  let '(i,(c,tele)):=nth l(GeneratedSlotList.rows x)(0,(0,0))in
  let e:=d+ctorNumFields x+l in
  q <~ ihParts g c tele(nth i ws defaultExpr)e;;
  Some(closeTelescope(map fvarTypeD(fst q))e
    (mkAppN(motVar g c)(snd q++[mkAppN(nth i fvs defaultExpr)(fst q)]))).
Definition conclusion g c x fvs res:=
  let ci:=nth c(genClasses g)defaultMajor in
  mkAppN(motVar g c)(skipn(majorNumParams ci)(getAppArgs res)++
    [mkAppN(EConst(cv_name(ctorVal x))(majorLevels ci))(majorArgs ci++fvs)]).
Theorem minor_parts:forall g c x d ty,minorTy g c x d=Some ty->exists fvs res ws ihs,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)d=Some(fvs,res) /\
  targetPiDomsWith fvs(ctorWalked x)=Some ws /\
  optionMapM(ihType g x d fvs ws)(seq 0(length(GeneratedSlotList.rows x)))=Some ihs /\
  ty=closeTelescope(map fvarTypeD fvs++ihs)d(conclusion g c x fvs res).
Proof.
  intros g c x d ty hr;unfold minorTy in hr;
    destruct(openPisAtFvars _ _ _)as[[fvs res]|]eqn:ho;try discriminate;cbn[optionBind fst snd]in hr;
    destruct(targetPiDomsWith _ _)as[ws|]eqn:hw;try discriminate;cbn[optionBind]in hr.
  change(optionBind(optionMapM(ihType g x d fvs ws)(seq 0(length(GeneratedSlotList.rows x))))
    (fun ihs=>Some(closeTelescope(map fvarTypeD fvs++ihs)d(conclusion g c x fvs res)))=Some ty)in hr.
  destruct(optionMapM _ _)as[ihs|]eqn:hi;try discriminate;inversion hr;subst ty.
  exists fvs,res,ws,ihs;repeat split;assumption||reflexivity.
Qed.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem minor_member:forall g pre rd s c x ihmeta,
  genSlots g=readSlots rd->prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  classMinorSlot rd c(cv_name(ctorVal x))=ret(s,ihmeta)->
  NoDup(map(fun x'=>cv_name(ctorVal x'))(nth c(genCtors g)[]))->In x(nth c(genCtors g)[])->
  forall rho values,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0 pre)values->
  exists ty,minorTy g c x(genNumParams g+s)=Some ty /\
  nth(genNumParams g+s)values(P.pt C M) ∈ˢ interp cval env phi
    (HoleMonotonicity.consList(firstn(genNumParams g+s)values)rho)(readAt(genNumParams g+s)ty).
Proof.
  intros g pre rd s c x ihmeta hslots hp hparams hs hu hx rho values hfit.
  destruct(MinorSlotFacts.checked_prefix_minor g pre rd s c x ihmeta hslots hp hparams hs hu hx)as[ty[ht hm]].
  destruct(GeneratedPrefixValues.fit_lookup C M H cval env phi pre 0 rho values hfit _ ty ht)as[v[hv hmem]].
  exists ty;split;[exact hm|rewrite(nth_error_nth _ _ (P.pt C M)hv);exact hmem].
Qed.
Theorem telescope_apply:forall fs dep body,
  ConstructorU4Slots.FieldsScoped dep fs->fvarRange body<=dep+length fs->forall rho value,
  value ∈ˢ interp cval env phi rho(readAt dep(closeTelescope fs dep body))->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep fs)xs->
  SpineModel.apps value xs ∈ˢ interp cval env phi(HoleMonotonicity.consList xs rho)(readAt(dep+length fs)body).
Proof.
  intros fs dep body hfs hb rho value hv xs hx;rewrite ConstructorU4Slots.closeN_telescope in hv by assumption.
  unfold ST in hv;rewrite <-InductiveValues.piFields_interp in hv.
  exact(GeneratedMotiveReading.piFields_apply C M H cval env phi(FlatTelescopeAccessibility.readFields dep fs)rho
    (fun sigma=>interp cval env phi sigma(readAt(dep+length fs)body))value hv xs hx).
Qed.
Theorem selected_minor_apply:forall g pre rd s c x ihmeta,
  genSlots g=readSlots rd->prefixBinders g=Some pre->length(genParams g)=genNumParams g->
  classMinorSlot rd c(cv_name(ctorVal x))=ret(s,ihmeta)->
  NoDup(map(fun x'=>cv_name(ctorVal x'))(nth c(genCtors g)[]))->In x(nth c(genCtors g)[])->
  forall rho values,HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields 0 pre)values->
  exists fvs res ws ihs,
  openPisAtFvars(ctorNumFields x)(ctorDeclared x)(genNumParams g+s)=Some(fvs,res) /\
  targetPiDomsWith fvs(ctorWalked x)=Some ws /\
  optionMapM(ihType g x(genNumParams g+s)fvs ws)(seq 0(length(GeneratedSlotList.rows x)))=Some ihs /\
  let prefix:=HoleMonotonicity.consList(firstn(genNumParams g+s)values)rho in
  ConstructorU4Slots.FieldsScoped(genNumParams g+s)(map fvarTypeD fvs++ihs)->
  fvarRange(conclusion g c x fvs res)<=genNumParams g+s+length(map fvarTypeD fvs++ihs)->forall args,
  HoleMonotonicity.SpineFit cval env phi prefix(FlatTelescopeAccessibility.readFields(genNumParams g+s)(map fvarTypeD fvs++ihs))args->
  SpineModel.apps(nth(genNumParams g+s)values(P.pt C M))args ∈ˢ
    interp cval env phi(HoleMonotonicity.consList args prefix)
      (readAt(genNumParams g+s+length(map fvarTypeD fvs++ihs))(conclusion g c x fvs res)).
Proof.
  intros g pre rd s c x ihmeta hslots hp hparams hs hu hx rho values hfit.
  destruct(minor_member g pre rd s c x ihmeta hslots hp hparams hs hu hx rho values hfit)as[ty[ht hm]].
  destruct(minor_parts g c x(genNumParams g+s)ty ht)as[fvs[res[ws[ihs[ho[hw[hi ->]]]]]]].
  exists fvs,res,ws,ihs;split;[exact ho|split;[exact hw|split;[exact hi|]]];cbn zeta;intros hfs hb args hargs.
  exact(telescope_apply _ _ _ hfs hb _ _ hm args hargs).
Qed.
End Reading.
End GeneratedMinorReading.
Print Assumptions GeneratedMinorReading.selected_minor_apply.
