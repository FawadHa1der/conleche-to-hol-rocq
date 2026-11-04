(** Retained constructor telescopes are source-framed types in their exact
    original contexts. Each normalization is interpreted only at valuations
    satisfying that context and its variable annotations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono FlatPosDeriv FieldWalkFacts
  FlatTeleAcc U4Slots FieldInvariants NormalTelescopeDomains NormalSourceFrames SourceFrame SourceContext SourceClaims
  ParameterContextBridge SourceFramedReading SourceFlatReading SourceTelescopeReading SourceFieldInvariants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRetainedTyping.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ConstructorFieldWalk SourceFrame SourceContext.
Module FT:=FlatTelescopeAccessibility.
Module SR:=SourceFramedReading.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation At:=(SR.At env model phi).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Lemma normal_frame:forall d e nf,Frame d e->opWhnf ops env d e=ret nf->Frame d nf.
Proof. intros d e nf hf hr;exact(proj1(normal d e nf hr hf)). Qed.
Theorem fields_denoted:forall ctx prog n d e kinds ads nds rest,FieldsD ops env ctx prog n d e kinds ads nds rest->
  forall rho,At rho d e->
  WellDenoted cv env phi rho(InductiveBlocks.mkPis(FT.readFields d nds)(readAt(d+n)rest)) /\
  IsTy(interp cv env phi rho(InductiveBlocks.mkPis(FT.readFields d nds)(readAt(d+n)rest))).
Proof.
  intros ctx prog n d e kinds ads nds rest hd;induction hd;intros rho ht.
  - cbn[FT.readFields InductiveBlocks.mkPis];rewrite Nat.add_0_r;exact(SR.at_type env model phi rho _ _ ht).
  - pose proof(SourceTelescopeReading.domain C M H env model phi rho dep a b ht)as ha.
    destruct(SourceFlatReading.reading env model phi ops normal ctx prog dep 0 a kind nf H0 rho ha)as[[hwn htn]hn].
    cbn[FT.readFields InductiveBlocks.mkPis];split;[|apply IsTy_piV].
    cbn[WellDenoted];split;[exact hwn|split;[exact htn|]].
    assert(hbody:forall x,x ∈ˢ interp cv env phi rho(readAt dep nf)->
      WellDenoted cv env phi(push x rho)(InductiveBlocks.mkPis(FT.readFields(S dep)nds)(readAt(dep+S n)rest)) /\
      IsTy(interp cv env phi(push x rho)(InductiveBlocks.mkPis(FT.readFields(S dep)nds)(readAt(dep+S n)rest)))).
    { intros x hx;unfold ST in hn,hx;rewrite <-hn in hx;replace(dep+S n)with(S dep+n)by lia.
      apply IHhd;exact(SR.at_open env model phi rho dep a b x ht hx). }
    split;intros x hx;[exact(proj1(hbody x hx))|exact(proj2(hbody x hx))].
Qed.
Theorem retained_type:forall ctx prog n d e kinds ads nds rest,FieldsD ops env ctx prog n d e kinds ads nds rest->
  forall rho,At rho d e->TypeAt cv env phi rho d(closeTelescope nds d rest).
Proof.
  intros ctx prog n d e kinds ads nds rest hd rho ht.
  destruct(SourceFieldInvariants.fields_scoped ops env normal_frame ctx prog n d e kinds ads nds rest hd
    (SourceFlatReading.at_frame env model phi rho d e ht))as[has[hns hrs]].
  destruct(fieldsD_lengths ops env ctx prog n d e kinds ads nds rest hd)as[hk[ha hn]].
  unfold TypeAt;rewrite(ConstructorU4Slots.closeN_telescope nds d rest hns ltac:(destruct hrs;lia)),hn.
  exact(fields_denoted ctx prog n d e kinds ads nds rest hd rho ht).
Qed.
Theorem framed:forall ctx prog n d e kinds ads nds rest,FieldsD ops env ctx prog n d e kinds ads nds rest->forall gamma,
  ParameterContextBridge.FramedType cv env phi gamma d e->
  ParameterContextBridge.FramedType cv env phi gamma d(closeTelescope nds d rest).
Proof.
  intros ctx prog n d e kinds ads nds rest hd gamma ht;destruct ht as[hf[hc hsem]].
  assert(hframes:forall d e out,opWhnf ops env d e=ret out->Frame d e->Frame d out /\LeavesSub out e).
  { intros d' e' out hr hf';destruct(normal d' e' out hr hf')as[hn[hl _]];auto. }
  destruct(NormalSourceFrames.fields ops env ctx prog hframes n d e kinds ads nds rest hd hf)as[hn hleaves].
  split;[exact hn|split;[exact(ctx_sub cv env phi d gamma e _ hleaves hc)|]].
  intros rho hs;destruct(hsem rho hs)as[hg hty];split.
  - exact(leaves_gr_sub cv env phi d e _ rho hleaves hg).
  - apply(retained_type ctx prog n d e kinds ads nds rest hd rho);exists gamma;split;[exact(conj hf(conj hc hsem))|exact hs].
Qed.
Theorem domains:forall ctx prog n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest->
  forall rho,At rho dep e->NormalTelescopeDomains.TypedReads cv env phi rho rho(FT.readFields dep nds)(FT.readFields dep ads).
Proof.
  intros ctx prog n dep e kinds ads nds rest hd;induction hd;intros rho ht;[exact I|].
  pose proof(proj2(SourceFlatReading.reading env model phi ops normal ctx prog dep 0 a kind nf H0 rho
    (SourceTelescopeReading.domain C M H env model phi rho dep a b ht)))as hn.
  cbn[FT.readFields NormalTelescopeDomains.TypedReads];split;[exact hn|].
  intros x hx;change(x ∈ˢ interp cv env phi rho(readAt dep nf))in hx;unfold ST in hn,hx;rewrite <-hn in hx.
  apply IHhd;exact(SR.at_open env model phi rho dep a b x ht hx).
Qed.
End Reading.
End SourceRetainedTyping.
Print Assumptions SourceRetainedTyping.framed.
