(** The executed generated-signature checks preserve basis and native
    metadata in the temporary recursor environment. Empty rule lists do not
    activate native definitions, and checked names cannot replace reserved
    basis entries. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import Syntax Semantics EnvExtend BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockRecursorFacts BareRecursorFacts SourceConstants SourceFrame SourceScopes CoreNative CoreLiteralGuards.
Import ListNotations.
Unset Implicit Arguments.
Module BareRecursorCapabilities.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Definition CVScoped cv:=SourceConstants.ClosedWithParams(cv_lparams cv)(cv_type cv).
Lemma checked_scoped:forall ops env cv,BlockRecursorFacts.ConstantChecked ops env cv->CVScoped cv.
Proof.
  intros ops env cv[_[_[_[hb[hf[hl hr]]]]]];split;[exact hl|split;[exact hf|]].
  apply SourceFrame.bounded_spec in hb;lia.
Qed.
Lemma nonrecursor:forall rs p i env n ci,
  (match ci with CIRec _ _ _ _=>False|_=>True end)->
  Env_find(B.consBlockRecsBare p i rs env)n=Some ci->Env_find env n=Some ci.
Proof.
  induction rs as[|[cv ni]rs ih];intros p i env n ci hn hf;[exact hf|].
  cbn[B.consBlockRecsBare]in hf;apply(ih p(S i)_ n ci hn)in hf.
  destruct(Env_find_prepend_inv env(CIRec cv(B.majorIdxAt p i)(B.rulePrefixAt p i)[])ci n hf)
    as[[he hc]|[he hc]];[subst ci;contradiction|exact hc].
Qed.
Lemma native:forall p ms cvs classes env n,
  CoreNative.natOpStored(classFeR p ms cvs classes env)n=true->CoreNative.natOpStored env n=true.
Proof.
  intros p ms cvs classes env n hs;unfold CoreNative.natOpStored in *.
  destruct(Env_find(classFeR p ms cvs classes env)n)as[ci|]eqn:hf;[destruct ci|];try discriminate.
  pose proof(nonrecursor _ p 0 env n(CIDefn val value hint)I hf)as ho;rewrite ho;reflexivity.
Qed.
Lemma batch_reserved:forall rs p i env,
  Forall(fun ca=>Name_mem(cv_name(fst ca))reservedBasisNames=false)rs->
  forall n,Name_mem n reservedBasisNames=true->Env_find(B.consBlockRecsBare p i rs env)n=Env_find env n.
Proof.
  induction rs as[|[cv ni]rs ih];intros p i env hu n hn;[reflexivity|].
  inversion hu as[|ca more hhead htail];subst;cbn[B.consBlockRecsBare];rewrite ih by assumption.
  change((if Name_eqb(cv_name cv)n then Some(CIRec cv(B.majorIdxAt p i)(B.rulePrefixAt p i)[])else Env_find env n)=Env_find env n).
  destruct(Name_eqb(cv_name cv)n)eqn:he;[apply Name_eqb_eq in he;subst n;cbn[fst]in hhead;congruence|reflexivity].
Qed.
Lemma nat_capability:forall env next,
  (forall n,Name_mem n reservedBasisNames=true->Env_find next n=Env_find env n)->
  (natLit_wf env->CoreLiteralGuards.natLitSupported env=true)->
  natLit_wf next->CoreLiteralGuards.natLitSupported next=true.
Proof.
  intros env next same old[c0[c1[h0[u0[h1 u1]]]]].
  rewrite(same natZeroName eq_refl)in h0;rewrite(same natSuccName eq_refl)in h1.
  unfold CoreLiteralGuards.natLitSupported;rewrite(same natName eq_refl),(same natZeroName eq_refl),(same natSuccName eq_refl).
  apply old;exists c0,c1;repeat split;assumption.
Qed.
Lemma batch_scopes:forall rs p i env,
  Forall(fun ca=>CVScoped(fst ca))rs->
  SourceScopes.Scoped env->SourceScopes.Scoped(B.consBlockRecsBare p i rs env).
Proof.
  induction rs as[|[cv ni]rs ih];intros p i env hn hw;[exact hw|].
  inversion hn;subst;cbn[B.consBlockRecsBare];apply ih;[assumption|].
  apply SourceScopes.cons;[exact hw|split;[assumption|intros v hv;discriminate]].
Qed.
Lemma mapped:forall(P:ConstantVal->Prop)ms cvs classes,
  Forall P cvs->Forall(fun ca=>P(fst ca))
    (map(fun q=>(fst q,majorNumIndices(nth(snd q)ms defaultMajor)))(combine cvs classes)).
Proof.
  intros P ms cvs;induction cvs as[|cv cvs ih];intros[|c cs]hf;cbn[combine map];try constructor.
  - inversion hf;subst;assumption.
  - inversion hf;subst;apply ih;assumption.
Qed.
Theorem generated:forall ops env p g k rcs incoming classes gens ms,
  classRecTysOk ops env g k rcs incoming classes=ret gens->
  SourceScopes.Scoped env->
  (forall n,Name_mem n reservedBasisNames=true->Env_find(classFeR p ms gens classes env)n=Env_find env n)/\
  SourceScopes.Scoped(classFeR p ms gens classes env).
Proof.
  intros ops env p g k rcs incoming classes gens ms hr hs.
  destruct(BlockRecursorFacts.classRecTysOk_checked _ _ _ _ _ _ _ _ hr)as[hl[hi[hc hgen]]].
  split.
  - apply batch_reserved;apply(mapped(fun cv=>Name_mem(cv_name cv)reservedBasisNames=false)ms gens classes).
    eapply Forall_impl;[|exact hgen];intros cv hcv;exact(proj1(proj2 hcv)).
  - apply batch_scopes;[apply(mapped CVScoped ms gens classes)|exact hs].
    eapply Forall_impl;[|exact hgen];intros cv hcv;exact(checked_scoped _ _ _ hcv).
Qed.
End BareRecursorCapabilities.
Print Assumptions BareRecursorCapabilities.generated.
