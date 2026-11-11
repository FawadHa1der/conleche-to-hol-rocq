(** Every field retained by the full nested positivity derivation has
    the same fitted payloads as the actual original constructor telescope.
    The proof follows the executed opening walk and source Red readings;
    it does not use the old global WhnfTypeReading interface. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatTeleAcc HoleMono
  NestedPosDeriv SourceClaims SourceFramedReading SourceNestedReading ParameterContextBridge.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedFields.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping NestedPositivity.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation At:=(SourceFramedReading.At env model phi).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Definition FieldsFit j:=match j with
  |tele prog base nf j cur kinds fields res=>forall raw tail,
    InductiveBlocks.stripPis nf(readAt(base+j)cur)=Some(raw,tail)->forall rho,
    At rho(base+j)cur->forall xs,
    HoleMonotonicity.SpineFit cv env phi rho(FlatTelescopeAccessibility.readFields(base+j)fields)xs<->
    HoleMonotonicity.SpineFit cv env phi rho raw xs
  |_=>True end.
Theorem fits:forall j ts,PosD ops env ctx j ts->FieldsFit j.
Proof.
  intros j ts deriv;induction deriv;cbn[FieldsFit];try exact I.
  - intros raw tail strip rho reading xs;inversion strip;reflexivity.
  - intros raw tail strip rho reading xs.
    cbn[readAt closeN InductiveBlocks.stripPis]in strip.
    destruct(InductiveBlocks.stripPis nf(closeN(base+j)1 b))as[[rawtail last]|]eqn:next;try discriminate.
    inversion strip;subst raw last.
    pose proof(SourceFramedReading.scope _ _(SourceNestedReading.at_frame env model phi rho(base+j)_ reading))as scope.
    assert(opened:readAt(S(base+j))(instantiate1 b(EFVar(base+j)a)0)=closeN(base+j)1 b).
    { apply closeN_open_binder;destruct scope;cbn in *;lia. }
    assert(domain:At rho(base+j)a).
    { destruct reading as[g[typed sat]];exists g;split;[exact(ParameterContextBridge.domain cv env phi g(base+j)a b typed)|exact sat]. }
    pose proof(proj2(SourceNestedReading.reading env model phi ops normal ctx _ _ deriv1 rho domain))as equal.
    assert(tailstrip:InductiveBlocks.stripPis nf(readAt(base+S j)(instantiate1 b(EFVar(base+j)a)0))=Some(rawtail,tail)).
    { replace(base+S j)with(S(base+j))by lia;rewrite opened;exact next. }
    destruct xs as[|x xs];[reflexivity|].
    cbn[FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit].
    change(x ∈ˢ interp cv env phi rho(readAt(base+j)nd)/\
      HoleMonotonicity.SpineFit cv env phi(push x rho)(FlatTelescopeAccessibility.readFields(S(base+j))nds)xs<->
      x ∈ˢ interp cv env phi rho(readAt(base+j)a)/\HoleMonotonicity.SpineFit cv env phi(push x rho)rawtail xs).
    rewrite <-equal;split;intros[member fit];split;[exact member| |exact member|].
    + replace(S(base+j))with(base+S j)in fit by lia.
      apply(proj1(IHderiv2 rawtail tail tailstrip(push x rho)ltac:(replace(base+S j)with(S(base+j))by lia;
        exact(SourceFramedReading.at_open env model phi rho(base+j)a b x reading member))xs));exact fit.
    + replace(S(base+j))with(base+S j)by lia.
      apply(proj2(IHderiv2 rawtail tail tailstrip(push x rho)ltac:(replace(base+S j)with(S(base+j))by lia;
        exact(SourceFramedReading.at_open env model phi rho(base+j)a b x reading member))xs));exact fit.
Qed.
End Fields.
End SourceNestedFields.
Print Assumptions SourceNestedFields.fits.
