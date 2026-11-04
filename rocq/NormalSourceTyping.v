(** The retained normalized telescope is a well-denoted source type
    in the original exact context. Every normal domain is justified by
    its positivity derivation and the same dependent argument membership. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono FlatPosDeriv FieldWalkFacts
  FlatReading FlatTeleAcc U4Slots FieldInvariants NormalTelescopeReading NormalSourceFrames
  SourceFrame SourceContext ParameterContextBridge.
Import ListNotations.
Unset Implicit Arguments.
Module NormalSourceTyping.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ConstructorFieldWalk SourceFrame SourceContext.
Module FT:=FlatTelescopeAccessibility.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem fields_denoted:forall ops ctx prog,WhnfTypeReading cval env phi ops->
  forall n d e kinds ads nds rest,FieldsD ops env ctx prog n d e kinds ads nds rest->Scoped d e->
  forall rho,TypeAt cval env phi rho d e->
  WellDenoted cval env phi rho(InductiveBlocks.mkPis(FT.readFields d nds)(readAt(d+n)rest)) /\
  IsTy(interp cval env phi rho(InductiveBlocks.mkPis(FT.readFields d nds)(readAt(d+n)rest))).
Proof.
  intros ops ctx prog hwh n d e kinds ads nds rest hd;induction hd;intros hs rho ht.
  - cbn[FT.readFields InductiveBlocks.mkPis];rewrite Nat.add_0_r;exact ht.
  - assert(ha:Scoped dep a)by(destruct hs;unfold Scoped;simpl in *;lia).
    assert(he:readAt(S dep)(instantiate1 b(EFVar dep a)0)=closeN dep 1 b).
    { apply closeN_open_binder;destruct hs;simpl in *;lia. }
    destruct ht as[hw ht];cbn[readAt closeN WellDenoted]in hw;destruct hw as[hwa[hta[hwb htb]]].
    destruct(FlatPositivityReading.flatD_typeReading C M H cval env phi ops ctx prog hwh dep 0 a kind nf H0 ha rho(conj hwa hta))as[[hwn htn]hn].
    cbn[FT.readFields InductiveBlocks.mkPis];split;[|apply IsTy_piV].
    cbn[WellDenoted];split;[exact hwn|split;[exact htn|]].
    assert(hbody:forall x,x ∈ˢ interp cval env phi rho(readAt dep nf)->
      WellDenoted cval env phi(push x rho)(InductiveBlocks.mkPis(FT.readFields(S dep)nds)(readAt(dep+S n)rest)) /\
      IsTy(interp cval env phi(push x rho)(InductiveBlocks.mkPis(FT.readFields(S dep)nds)(readAt(dep+S n)rest)))).
    { intros x hx;unfold ST in hn,hx;rewrite <-hn in hx;replace(dep+S n)with(S dep+n)by lia.
      apply IHhd;[apply scoped_open_body;exact hs|].
      unfold TypeAt;rewrite he;split;[exact(hwb x hx)|exact(htb x hx)]. }
    split;intros x hx;[exact(proj1(hbody x hx))|exact(proj2(hbody x hx))].
Qed.
Theorem retained_type:forall ops ctx prog,WhnfTypeReading cval env phi ops->
  forall n d e kinds ads nds rest,FieldsD ops env ctx prog n d e kinds ads nds rest->Scoped d e->
  forall rho,TypeAt cval env phi rho d e->TypeAt cval env phi rho d(closeTelescope nds d rest).
Proof.
  intros ops ctx prog hwh n d e kinds ads nds rest hd hs rho ht.
  destruct(ConstructorFieldInvariants.fieldsD_scoped C M H cval env phi ops ctx prog hwh n d e kinds ads nds rest hd hs)as[has[hns hrs]].
  destruct(fieldsD_lengths ops env ctx prog n d e kinds ads nds rest hd)as[hk[ha hn]].
  unfold TypeAt;rewrite(ConstructorU4Slots.closeN_telescope nds d rest hns ltac:(destruct hrs;lia)),hn.
  exact(fields_denoted ops ctx prog hwh n d e kinds ads nds rest hd hs rho ht).
Qed.
Theorem framed:forall ops ctx prog,WhnfTypeReading cval env phi ops->
  (forall d e out,opWhnf ops env d e=ret out->Frame d e->Frame d out /\LeavesSub out e)->
  forall n d e kinds ads nds rest,FieldsD ops env ctx prog n d e kinds ads nds rest->forall gamma,
  ParameterContextBridge.FramedType cval env phi gamma d e->
  ParameterContextBridge.FramedType cval env phi gamma d(closeTelescope nds d rest).
Proof.
  intros ops ctx prog hwh hframes n d e kinds ads nds rest hd gamma[hf[hc ht]].
  destruct(NormalSourceFrames.fields ops env ctx prog hframes n d e kinds ads nds rest hd hf)as[hn hleaves].
  split;[exact hn|split;[exact(ctx_sub cval env phi d gamma e _ hleaves hc)|]].
  intros rho hs;destruct(ht rho hs)as[hg hty];split.
  - exact(leaves_gr_sub cval env phi d e _ rho hleaves hg).
  - apply(retained_type ops ctx prog hwh n d e kinds ads nds rest hd);[split;[apply wscoped_range;exact(proj1 hf)|exact(proj1(proj2 hf))]|exact hty].
Qed.
End Reading.
End NormalSourceTyping.
Print Assumptions NormalSourceTyping.framed.
