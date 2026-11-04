(** Retained field-telescope readings and return grading from actual source
    annotation contexts. Normal-domain membership transports back to the
    original domain before opening the dependent continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FieldWalkFacts FieldInvariants FlatTeleAcc InductiveValues
  ConstructorTypeReading CtorReturn SourceFrame SourceClaims SourceFramedReading SourceFlatReading ParameterContextBridge IndexedCtor.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTelescopeReading.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ConstructorFieldWalk.
Module SR:=SourceFramedReading.
Module HM:=HoleMonotonicity.
Module HF:=MemberHoleFrames.
Module FT:=FlatTelescopeAccessibility.
Module IV:=InductiveValues.
Module IC:=IndexedConstructors.
Module CT:=ConstructorTypeReading.
Module CR:=ConstructorReturnReading.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation At:=(SR.At env model phi).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Lemma domain:forall rho d A B,At rho d(EForall A B)->At rho d A.
Proof. intros rho d A B[g[ht hs]];exists g;split;[exact(ParameterContextBridge.domain cv env phi g d A B ht)|exact hs]. Qed.
Theorem type_reading:forall ctx prog n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest->forall rho,
  At rho dep e->interp cv env phi rho(readAt dep e)=IV.piFields C M H cv env phi rho(FT.readFields dep nds)
    (fun s=>interp cv env phi s(readAt(dep+n)rest)).
Proof.
  intros ctx prog n dep e kinds ads nds rest hd;induction hd;intros rho ht.
  - cbn[FT.readFields IV.piFields];rewrite Nat.add_0_r;reflexivity.
  - pose proof(SR.scope _ _(SourceFlatReading.at_frame env model phi rho dep _ ht))as hs.
    assert(he:readAt(S dep)(instantiate1 b(EFVar dep a)0)=closeN dep 1 b).
    { apply closeN_open_binder;destruct hs;simpl in *;lia. }
    pose proof(proj2(SourceFlatReading.reading env model phi ops normal ctx prog dep 0 a kind nf H0 rho(domain rho dep a b ht)))as hn.
    change(interp cv env phi rho(readAt dep(EForall a b)))with
      (piV(interp cv env phi rho(readAt dep a))(fun x=>interp cv env phi(push x rho)(closeN dep 1 b))).
    change(piV(interp cv env phi rho(readAt dep a))(fun x=>interp cv env phi(push x rho)(closeN dep 1 b))=
      piV(interp cv env phi rho(readAt dep nf))(fun x=>IV.piFields C M H cv env phi(push x rho)(FT.readFields(S dep)nds)
        (fun s=>interp cv env phi s(readAt(dep+S n)rest)))).
    rewrite <-hn;apply piV_congr;intros x hx.
    rewrite <-he;replace(dep+S n)with(S dep+n)by lia;apply IHhd;exact(SR.at_open env model phi rho dep a b x ht hx).
Qed.
Theorem tail:forall ctx prog n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest->forall rho,
  At rho dep e->forall xs,HM.SpineFit cv env phi rho(FT.readFields dep nds)xs->At(HM.consList xs rho)(dep+n)rest.
Proof.
  intros ctx prog n dep e kinds ads nds rest hd;induction hd;intros rho ht[|x xs]hfit;
    cbn[FT.readFields HM.SpineFit]in hfit;try contradiction.
  - cbn[HM.consList];rewrite Nat.add_0_r;exact ht.
  - destruct hfit as[hx hxs];pose proof(proj2(SourceFlatReading.reading env model phi ops normal ctx prog dep 0 a kind nf H0 rho(domain rho dep a b ht)))as he.
    change(x ∈ˢ interp cv env phi rho(readAt dep nf))in hx;rewrite <-he in hx.
    change(At(HM.consList xs(push x rho))(dep+S n)rest);replace(dep+S n)with(S dep+n)by lia.
    apply(IHhd(push x rho)(SR.at_open env model phi rho dep a b x ht hx)xs hxs).
Qed.
Theorem constructor_type:forall ctx prog np k n crest kinds ads nds rest,
  FieldsD ops env ctx prog n(np+k)crest kinds ads nds rest->forall u ids params x m ty,
  m<k->getAppFn rest=EFVar(np+m)ty->At(HF.frame C M H cv env phi k u ids params x)(np+k)crest->
  (forall xs,HM.SpineFit cv env phi(HF.frame C M H cv env phi k u ids params x)(FT.readFields(np+k)nds)xs->
    HM.SpineFit cv env phi params(ids m)(map(interp cv env phi(HM.consList xs(HF.frame C M H cv env phi k u ids params x)))
      (map(readAt(np+k+n))(getAppArgs rest))))->
  interp cv env phi(HF.frame C M H cv env phi k u ids params x)(readAt(np+k)crest)=
  IV.piFields C M H cv env phi(HF.frame C M H cv env phi k u ids params x)(FT.readFields(np+k)nds)
    (fun rho=>P.app C M(x m)(IC.indexValue C M H cv env phi(u m)rho(map(readAt(np+k+n))(getAppArgs rest)))).
Proof.
  intros ctx prog np k n crest kinds ads nds rest hd u ids params x m ty hm hh ht hfit.
  etransitivity;[exact(type_reading ctx prog n(np+k)crest kinds ads nds rest hd _ ht)|].
  apply CT.piFields_leaf_congr;intros xs hxs;apply(CT.member_return_read C M H cv env phi np k n u ids params x m rest ty xs hm);[|exact hh|apply hfit;exact hxs].
  pose proof(CR.spineFit_length V ST cv env phi(FT.readFields(np+k)nds)_ xs hxs)as hl.
  destruct(fieldsD_lengths ops env ctx prog n(np+k)crest kinds ads nds rest hd)as[hk[ha hns]];rewrite ConstructorFieldInvariants.readFields_length in hl;lia.
Qed.
End Reading.
End SourceTelescopeReading.
Print Assumptions SourceTelescopeReading.tail.
Print Assumptions SourceTelescopeReading.constructor_type.
