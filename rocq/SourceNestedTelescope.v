(** The complete keyed positivity telescope retains its source type
    reading, typed normal domains and a framed residual at every fitted
    spine. Normal-domain membership is transported to the original domain
    before opening each dependent continuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc
  InductiveValues NestedPosDeriv SourceClaims SourceFramedReading SourceNestedReading
  SourceRawTelescope ParameterContextBridge NestedPosShape ConstructorTypeReading CtorReturn IndexedCtor FieldInvariants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedTelescope.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono NestedPositivity.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation At:=(SourceFramedReading.At env model phi).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Lemma domain:forall rho d A B,At rho d(EForall A B)->At rho d A.
Proof.
  intros rho d A B[g[ht hs]];exists g;split;
    [exact(ParameterContextBridge.domain cv env phi g d A B ht)|exact hs].
Qed.
Definition TypeReading j:=match j with
  |tele prog base nf j cur kinds fields res=>forall rho,At rho(base+j)cur->
    interp cv env phi rho(readAt(base+j)cur)=
    InductiveValues.piFields C M H cv env phi rho(FlatTelescopeAccessibility.readFields(base+j)fields)
      (fun s=>interp cv env phi s(readAt(base+j+nf)res))
  |_=>True end.
Theorem type_reading:forall j ts,PosD ops env ctx j ts->TypeReading j.
Proof.
  intros j ts deriv;induction deriv;cbn[TypeReading];try exact I.
  - intros rho ht;cbn[FlatTelescopeAccessibility.readFields InductiveValues.piFields];rewrite Nat.add_0_r;reflexivity.
  - intros rho ht.
    pose proof(SourceFramedReading.scope _ _(SourceNestedReading.at_frame env model phi rho(base+j)_ ht))as hs.
    assert(opened:readAt(S(base+j))(instantiate1 b(EFVar(base+j)a)0)=closeN(base+j)1 b).
    { apply closeN_open_binder;destruct hs;cbn in *;lia. }
    pose proof(proj2(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv1 rho
      (domain rho(base+j)a b ht)))as equal.
    change(piV(interp cv env phi rho(readAt(base+j)a))
      (fun x=>interp cv env phi(push x rho)(closeN(base+j)1 b))=
      piV(interp cv env phi rho(readAt(base+j)nd))
        (fun x=>InductiveValues.piFields C M H cv env phi(push x rho)
          (FlatTelescopeAccessibility.readFields(S(base+j))nds)
          (fun s=>interp cv env phi s(readAt(base+j+S nf)res)))).
    rewrite <-equal;apply piV_congr;intros x hx;rewrite <-opened.
    replace(S(base+j))with(base+S j)by lia.
    replace(base+j+S nf)with(base+S j+nf)by lia.
    apply IHderiv2;replace(base+S j)with(S(base+j))by lia.
    exact(SourceFramedReading.at_open env model phi rho(base+j)a b x ht hx).
Qed.
Definition TailReading j:=match j with
  |tele prog base nf j cur kinds fields res=>forall rho,At rho(base+j)cur->forall xs,
    HoleMonotonicity.SpineFit cv env phi rho(FlatTelescopeAccessibility.readFields(base+j)fields)xs->
    At(HoleMonotonicity.consList xs rho)(base+j+nf)res
  |_=>True end.
Theorem tail:forall j ts,PosD ops env ctx j ts->TailReading j.
Proof.
  intros j ts deriv;induction deriv;cbn[TailReading];try exact I.
  - intros rho ht[|x xs]fit;cbn[FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit]in fit;
      [cbn[HoleMonotonicity.consList];rewrite Nat.add_0_r;exact ht|contradiction].
  - intros rho ht[|x xs]fit;cbn[FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit]in fit;
      [contradiction|destruct fit as[hx tailfit]].
    pose proof(proj2(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv1 rho
      (domain rho(base+j)a b ht)))as equal.
    change(x ∈ˢ interp cv env phi rho(readAt(base+j)nd))in hx;rewrite <-equal in hx.
    change(At(HoleMonotonicity.consList xs(push x rho))(base+j+S nf)res).
    replace(base+j+S nf)with(base+S j+nf)by lia;apply IHderiv2.
    + replace(base+S j)with(S(base+j))by lia.
      exact(SourceFramedReading.at_open env model phi rho(base+j)a b x ht hx).
    + replace(base+S j)with(S(base+j))by lia;exact tailfit.
Qed.
Definition GoodFields j:=match j with
  |tele prog base nf j cur kinds fields res=>forall rho,At rho(base+j)cur->
    SourceRawTelescope.Good cv env phi(FlatTelescopeAccessibility.readFields(base+j)fields)rho
  |_=>True end.
Theorem good:forall j ts,PosD ops env ctx j ts->GoodFields j.
Proof.
  intros j ts deriv;induction deriv;cbn[GoodFields];try exact I.
  - intros rho ht;exact I.
  - intros rho ht.
    destruct(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv1 rho
      (domain rho(base+j)a b ht))as[[denoted typed]equal].
    split;[exact denoted|split;[exact typed|]].
    intros x hx;replace(S(base+j))with(base+S j)by lia;apply IHderiv2.
    replace(base+S j)with(S(base+j))by lia.
    apply(SourceFramedReading.at_open env model phi rho(base+j)a b x ht).
    change(x ∈ˢ interp cv env phi rho(readAt(base+j)nd))in hx;rewrite <-equal in hx;exact hx.
Qed.
Theorem constructor_type:forall prog np k n crest kinds fields res ts,
  PosD ops env ctx(tele prog(np+k)n 0 crest kinds fields res)ts->forall u ids params x m ty,
  m<k->getAppFn res=EFVar(np+m)ty->
  At(MemberHoleFrames.frame C M H cv env phi k u ids params x)(np+k)crest->
  (forall xs,HoleMonotonicity.SpineFit cv env phi(MemberHoleFrames.frame C M H cv env phi k u ids params x)
      (FlatTelescopeAccessibility.readFields(np+k)fields)xs->
    HoleMonotonicity.SpineFit cv env phi params(ids m)
      (map(interp cv env phi(HoleMonotonicity.consList xs(MemberHoleFrames.frame C M H cv env phi k u ids params x)))
        (map(readAt(np+k+n))(getAppArgs res))))->
  interp cv env phi(MemberHoleFrames.frame C M H cv env phi k u ids params x)(readAt(np+k)crest)=
    InductiveValues.piFields C M H cv env phi(MemberHoleFrames.frame C M H cv env phi k u ids params x)
      (FlatTelescopeAccessibility.readFields(np+k)fields)
      (fun rho=>P.app C M(x m)(IndexedConstructors.indexValue C M H cv env phi(u m)rho
        (map(readAt(np+k+n))(getAppArgs res)))).
Proof.
  intros prog np k n crest kinds fields res ts deriv u ids params x m ty bound head reading fit.
  pose proof(type_reading _ _ deriv)as equal;cbn[TypeReading]in equal;rewrite Nat.add_0_r in equal.
  etransitivity;[exact(equal _ reading)|].
  apply ConstructorTypeReading.piFields_leaf_congr;intros xs fitted.
  apply(ConstructorTypeReading.member_return_read C M H cv env phi np k n u ids params x m res ty xs bound);
    [|exact head|exact(fit xs fitted)].
  pose proof(ConstructorReturnReading.spineFit_length V ST cv env phi
    (FlatTelescopeAccessibility.readFields(np+k)fields)_ xs fitted)as count.
  pose proof(NestedPosShape.telescope ops env ctx
    (SourceNestedReading.normal_frame env model phi ops normal)_ _ deriv)as shape.
  cbn[NestedPosShape.TelescopeOutput]in shape;rewrite Nat.add_0_r in shape.
  destruct(shape(SourceNestedReading.at_frame env model phi _ _ _ reading))as[frames[resframe[kindlen fieldlen]]].
  rewrite ConstructorFieldInvariants.readFields_length,fieldlen in count;exact count.
Qed.
End Reading.
End SourceNestedTelescope.
Print Assumptions SourceNestedTelescope.type_reading.
Print Assumptions SourceNestedTelescope.tail.
Print Assumptions SourceNestedTelescope.good.
Print Assumptions SourceNestedTelescope.constructor_type.
