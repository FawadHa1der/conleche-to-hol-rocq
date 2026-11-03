(** Read the actual retained constructor return through the installed
    former and connect the checked crest to its constructed Pi type. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping FlatPosMono FieldWalkFacts FieldInvariants FlatTeleAcc
  SpineModel HoleMono HoleFrame CtorReturn IndexedCtor InductiveValues NormalTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorTypeReading.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ConstructorFieldWalk.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Module CR:=ConstructorReturnReading.
Module IC:=IndexedConstructors.
Module IV:=InductiveValues.
Module FT:=FlatTelescopeAccessibility.
Module NR:=NormalTelescopeReading.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Lemma piFields_leaf_congr:forall fs rho leaf leaf',
  (forall xs,HM.SpineFit cval env phi rho fs xs->leaf(HM.consList xs rho)=leaf'(HM.consList xs rho))->
  IV.piFields C M H cval env phi rho fs leaf=IV.piFields C M H cval env phi rho fs leaf'.
Proof.
  induction fs as[|f fs ih];intros rho leaf leaf' he;[exact(he[]I)|].
  cbn[IV.piFields];apply piV_congr;intros x hx;apply ih;intros xs hxs;apply(he(x::xs));split;assumption.
Qed.
Theorem member_return_read:forall np k n u ids params x m rest ty xs,
  m<k->length xs=n->getAppFn rest=EFVar(np+m)ty ->
  HM.SpineFit cval env phi params(ids m)
    (map(interp cval env phi(HM.consList xs(HF.frame C M H cval env phi k u ids params x)))
      (map(readAt(np+k+n))(getAppArgs rest)))->
  interp cval env phi(HM.consList xs(HF.frame C M H cval env phi k u ids params x))(readAt(np+k+n)rest)=
  P.app C M(x m)(IC.indexValue C M H cval env phi(u m)
    (HM.consList xs(HF.frame C M H cval env phi k u ids params x))(map(readAt(np+k+n))(getAppArgs rest))).
Proof.
  intros np k n u ids params x m rest ty xs hm hn hh hf.
  rewrite(readAt_appFn rest(np+k+n)),hh,SpineModel.interp_apps;cbn[readAt closeN interp].
  rewrite CR.consList_high by lia.
  replace(0+(np+k+n-1-(np+m))-length xs)with(k-1-m)by lia.
  rewrite(HF.frame_hole C M H cval env phi k u ids params x m hm).
  unfold HF.holeVal;rewrite(HF.holeFam_app C M H cval env phi(ids m)params _ _ hf);reflexivity.
Qed.
Theorem fieldsD_constructor_type:forall ops ctx prog,WhnfTypeReading cval env phi ops ->
  forall np k n crest kinds ads nds rest,
  FieldsD ops env ctx prog n(np+k)crest kinds ads nds rest ->Scoped(np+k)crest ->
  forall u ids params x m ty,m<k->getAppFn rest=EFVar(np+m)ty ->
  TypeAt cval env phi(HF.frame C M H cval env phi k u ids params x)(np+k)crest ->
  (forall xs,HM.SpineFit cval env phi(HF.frame C M H cval env phi k u ids params x)(FT.readFields(np+k)nds)xs ->
    HM.SpineFit cval env phi params(ids m)
      (map(interp cval env phi(HM.consList xs(HF.frame C M H cval env phi k u ids params x)))
        (map(readAt(np+k+n))(getAppArgs rest)))) ->
  interp cval env phi(HF.frame C M H cval env phi k u ids params x)(readAt(np+k)crest)=
  IV.piFields C M H cval env phi(HF.frame C M H cval env phi k u ids params x)(FT.readFields(np+k)nds)
    (fun rho=>P.app C M(x m)(IC.indexValue C M H cval env phi(u m)rho(map(readAt(np+k+n))(getAppArgs rest)))).
Proof.
  intros ops ctx prog hwh np k n crest kinds ads nds rest hd hs u ids params x m ty hm hh ht hfit.
  etransitivity;[exact(NR.fieldsD_typeReading C M H cval env phi ops ctx prog hwh n(np+k)crest kinds ads nds rest hd hs _ ht)|].
  apply piFields_leaf_congr;intros xs hxs;apply(member_return_read np k n u ids params x m rest ty xs hm);[|exact hh|apply hfit;exact hxs].
  pose proof(CR.spineFit_length V ST cval env phi(FT.readFields(np+k)nds)_ xs hxs)as hl.
  destruct(fieldsD_lengths ops env ctx prog n(np+k)crest kinds ads nds rest hd)as[hk[ha hns]].
  rewrite ConstructorFieldInvariants.readFields_length in hl;lia.
Qed.
End Reading.
End ConstructorTypeReading.
Print Assumptions ConstructorTypeReading.fieldsD_constructor_type.
