(** Universe bounds checked on the retained telescope transfer to
    the original positivity fields. Exact reopening identifies each domain;
    no dependent-function injectivity or inhabited-telescope premise is
    used to establish the bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono FlatTeleAcc TupleTower
  FieldWalkFacts FieldInvariants U4Slots SourceFrame SourceContext SourceClaims ParameterContextBridge
  NormalTelescopeDomains NormalSourceTyping CheckedUniverseDomains SourceRetainedTyping SourceFieldInvariants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRetainedBounds.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono ConstructorFieldWalk SourceFrame SourceContext.
Module FT:=FlatTelescopeAccessibility.
Lemma opened_fields:forall n e d fvs rest,openPisAtFvars n e d=Some(fvs,rest)->Scoped d e->forall fs tail,
  length fs=n->readAt d e=InductiveBlocks.mkPis fs tail->FT.readFields d(map fvarTypeD fvs)=fs.
Proof.
  induction n;intros e d fvs rest ho hs fs tail hlen he.
  - cbn[openPisAtFvars]in ho;inversion ho;subst fvs;destruct fs;[reflexivity|discriminate].
  - destruct e;cbn[openPisAtFvars]in ho;try discriminate;
      destruct(openPisAtFvars n(instantiate1 e2(EFVar d e1)0)(S d))as[[vs leaf]|]eqn:hh;try discriminate;
      inversion ho;subst fvs rest;destruct fs as[|f fs];[discriminate|].
    cbn[readAt closeN InductiveBlocks.mkPis]in he;inversion he as[[hdom htail]].
    cbn[map fvarTypeD FT.readFields];f_equal.
    apply(IHn _ _ _ _ hh(scoped_open_body d e1 e2 hs)fs tail ltac:(cbn[length]in hlen;lia)).
    unfold readAt;rewrite closeN_open_binder;[exact htail|destruct hs;simpl in *;lia|destruct hs;simpl in *;lia].
Qed.
Section Bounds.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem transport:forall fs gs source target,NormalTelescopeDomains.TypedReads cval env phi source target fs gs->forall w,
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env phi source fs)<->
  TupleTowers.BoundS C M w(TupleTowers.teleOfFields C M H cval env phi target gs).
Proof.
  induction fs;intros[|g gs]source target hr w;try contradiction;[reflexivity|].
  destruct hr as[he hr];cbn[TupleTowers.teleOfFields TupleTowers.BoundS];unfold ST in *;rewrite he.
  apply and_iff_compat_l;split;intros hh x hx.
  - exact(proj1(IHfs gs _ _(hr x hx)w)(hh x hx)).
  - exact(proj2(IHfs gs _ _(hr x hx)w)(hh x hx)).
Qed.
Theorem checked:forall ctx prog n d e kinds ads nds rest,
  FieldsD ops env ctx prog n d e kinds ads nds rest->forall gamma,
  ParameterContextBridge.FramedType cval env phi gamma d e->forall fvs tail s idxArgs sorts,
  openPisAtFvars n(closeTelescope nds d rest)d=Some(fvs,tail)->
  checkStructFieldSortsI ops env(InductiveBlocks.levelIsProp s)false s d fvs idxArgs n=ret sorts->
  forall rho,Sat cval env phi gamma rho->Level_eval phi s<>0->
  TupleTowers.BoundS C M(Level_eval phi s)(TupleTowers.teleOfFields C M H cval env phi rho(FT.readFields d ads)).
Proof.
  intros ctx prog n d e kinds ads nds rest hd gamma ht fvs tail s idxArgs sorts ho hc rho hs hn.
  assert(hscope:Scoped d e)by(split;[apply wscoped_range;exact(proj1(proj1 ht))|exact(proj1(proj2(proj1 ht)))]).
  pose proof(SourceRetainedTyping.framed C M H env model phi ops normal ctx prog n d e kinds ads nds rest hd gamma ht)as hnormal.
  pose proof(CheckedUniverseDomains.checked C M H env model phi ops infer sort n _ d fvs tail gamma rho s idxArgs sorts false ho hnormal hs hc hn)as hbound.
  destruct(SourceFieldInvariants.fields_scoped ops env (SourceRetainedTyping.normal_frame C M H env model phi ops normal) ctx prog n d e kinds ads nds rest hd (proj1 ht))as[has[hns hrs]].
  destruct(fieldsD_lengths _ _ _ _ _ _ _ _ _ _ _ hd)as[hk[ha hnlen]].
  assert(hdom:FT.readFields d(map fvarTypeD fvs)=FT.readFields d nds).
  { apply(opened_fields n _ d fvs tail ho)with(tail:=readAt(d+length nds)rest);[split;[apply wscoped_range;exact(proj1(proj1 hnormal))|exact(proj1(proj2(proj1 hnormal)))]| |].
    - rewrite ConstructorFieldInvariants.readFields_length;exact hnlen.
    - apply(ConstructorU4Slots.closeN_telescope nds d rest hns);destruct hrs;lia. }
  rewrite hdom in hbound.
  apply(proj1(transport(FT.readFields d nds)(FT.readFields d ads)rho rho
    (SourceRetainedTyping.domains C M H env model phi ops normal ctx prog n d e kinds ads nds rest hd rho(ex_intro _ gamma(conj ht hs)))
    (Level_eval phi s)));exact hbound.
Qed.
End Bounds.
End SourceRetainedBounds.
Print Assumptions SourceRetainedBounds.checked.
