(** Typed retained fields at precisely their preceding arguments. The
    source annotation context travels through each opened binder, so every
    normalization is applied at a satisfying source valuation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosDeriv FlatPosMono HoleMono FieldWalkFacts FlatTeleAcc
  SourceClaims SourceFramedReading SourceFlatReading SourceTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFieldPrefix.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivity FlatPositivityMono ConstructorFieldWalk.
Section Typed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Theorem typed:forall ctx prog n dep crest kinds ads nds rest,FieldsD ops env ctx prog n dep crest kinds ads nds rest->
  forall rho,SourceFramedReading.At env model phi rho dep crest->forall xs,
  HoleMonotonicity.SpineFit cval env phi rho(FlatTelescopeAccessibility.readFields dep nds)xs->
  forall j nf v,nth_error nds j=Some nf->nth_error xs j=Some v->
  TypeAt cval env phi(HoleMonotonicity.consList(firstn j xs)rho)(dep+j)nf /\
  v ∈ˢ interp cval env phi(HoleMonotonicity.consList(firstn j xs)rho)(readAt(dep+j)nf).
Proof.
  intros ctx prog n dep crest kinds ads nds rest hd;induction hd;
    intros rho ht[|x xs]hf j nf0 v hn hv;cbn[FlatTelescopeAccessibility.readFields HoleMonotonicity.SpineFit]in hf;try contradiction.
  - destruct j;discriminate.
  - destruct hf as[hx hxs].
    destruct(SourceFlatReading.reading env model phi ops normal ctx prog dep 0 a kind nf H0 rho
      (SourceTelescopeReading.domain C M H env model phi rho dep a b ht))as[hnf he].
    destruct j as[|j].
    + simpl in hn,hv;inversion hn;inversion hv;subst nf0 v;rewrite Nat.add_0_r;split;assumption.
    + simpl in hn,hv;change(TypeAt cval env phi(HoleMonotonicity.consList(firstn j xs)(push x rho))(dep+S j)nf0 /\
        v ∈ˢ interp cval env phi(HoleMonotonicity.consList(firstn j xs)(push x rho))(readAt(dep+S j)nf0)).
      replace(dep+S j)with(S dep+j)by lia;apply(IHhd(push x rho));[|exact hxs|exact hn|exact hv].
      change(x ∈ˢ interp cval env phi rho(readAt dep nf))in hx;unfold ST in he,hx;rewrite <-he in hx.
      exact(SourceFramedReading.at_open env model phi rho dep a b x ht hx).
Qed.
End Typed.
End SourceFieldPrefix.
Print Assumptions SourceFieldPrefix.typed.
