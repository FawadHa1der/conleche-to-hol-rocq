(** Domain agreement along the actual framed dependent field telescope.
    Each normalization is used in its satisfied source context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall BlockPositivity
  OpenSyntaxFacts OpenTyping FlatPosMono FieldWalkFacts FlatTeleAcc HoleMono NormalTelescopeDomains
  SourceClaims SourceFramedReading SourceFlatReading SourceTelescopeReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTelescopeDomains.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ConstructorFieldWalk NormalTelescopeDomains.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Theorem domains:forall ctx prog n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest->forall rho,
  SourceFramedReading.At env model phi rho dep e->
  TypedReads cval env phi rho rho(FlatTelescopeAccessibility.readFields dep nds)(FlatTelescopeAccessibility.readFields dep ads).
Proof.
  intros ctx prog n dep e kinds ads nds rest hd;induction hd;intros rho ht;[exact I|].
  pose proof(proj2(SourceFlatReading.reading env model phi ops normal ctx prog dep 0 a kind nf H0 rho
    (SourceTelescopeReading.domain C M H env model phi rho dep a b ht)))as hn.
  cbn[FlatTelescopeAccessibility.readFields TypedReads];split;[exact hn|].
  intros x hx;change(x ∈ˢ interp cval env phi rho(readAt dep nf))in hx;rewrite <-hn in hx.
  apply IHhd;exact(SourceFramedReading.at_open env model phi rho dep a b x ht hx).
Qed.
Theorem opened_domains:forall ctx prog n dep e kinds ads nds rest,FieldsD ops env ctx prog n dep e kinds ads nds rest->
  forall vs tail,openPisAtFvars n e dep=Some(vs,tail)->forall rho,SourceFramedReading.At env model phi rho dep e->
  TypedReads cval env phi rho rho(FlatTelescopeAccessibility.readFields dep nds)(FlatTelescopeAccessibility.readFields dep(map fvarTypeD vs)).
Proof.
  intros ctx prog n dep e kinds ads nds rest hd vs tail ho rho ht.
  destruct(fieldsD_opened ops env ctx prog n dep e kinds ads nds rest hd)as[vs'[ho' hv]].
  rewrite ho in ho';inversion ho';subst vs' tail;rewrite hv;exact(domains ctx prog n dep e kinds ads nds rest hd rho ht).
Qed.
End Reading.
End SourceTelescopeDomains.
Print Assumptions SourceTelescopeDomains.opened_domains.
