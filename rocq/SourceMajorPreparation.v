(** Source major preparation in exact K/eta/normalization order. The
    non-eta branches consume checked fabrication and literal proofs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall IotaExecution MajorPreparation
  CoreLiterals SourceClaims SourceReduction SourceLiteral.
Import ListNotations.
Unset Implicit Arguments.
Module SourceMajorPreparation.
Import BlockInstallation IotaExecution MajorPreparation CoreLiterals.
Section Preparation.
Context {V : Type} `{ST : SetTheory V}.
Variable(env:Env)(m:EnvModel env)(phi:Name->nat)(mode:CheckMode)(r:MajorPreparation.Calls)(d:nat).
Hypothesis whnf_calls:forall a b,opWhnf(fullOps r)env d a=ret b ->SourceClaims.Red env m phi d a b.
Lemma literal : forall a b,litMajorToCtor(fullOps r)env d a=ret b ->SourceClaims.Red env m phi d a b.
Proof.
  intros a b h;destruct a;try(inversion h;apply SourceReduction.refl).
  destruct l;cbn[litMajorToCtor litToCtorIfNat]in h.
  - destruct(natLitSupported env)eqn:hn;inversion h;subst b;[apply SourceLiteral.nat_expansion;exact hn|apply SourceReduction.refl].
  - destruct(strLitSupported env)eqn:hs;[|inversion h;apply SourceReduction.refl].
    eapply SourceReduction.trans;[apply SourceLiteral.str_expansion;exact hs|apply whnf_calls;exact h].
Qed.
Lemma projection_literal : forall a b,projLitToCtor(fullOps r)env d a=ret b ->SourceClaims.Red env m phi d a b.
Proof.
  intros a b h;destruct a;try(inversion h;apply SourceReduction.refl).
  destruct l;cbn[projLitToCtor]in h;[inversion h;apply SourceReduction.refl|].
  destruct(strLitSupported env)eqn:hs;[|inversion h;apply SourceReduction.refl].
  eapply SourceReduction.trans;[apply SourceLiteral.str_expansion;exact hs|apply whnf_calls;exact h].
Qed.
Variable(recName:Name)(rules:list RecRule).
Hypothesis no_eta:forall rl,In rl rules ->rr_eta rl=false.
Hypothesis fabrication:forall tmaj major fab out,
  checkedFabrication mode r env d tmaj major fab=ret out ->SourceClaims.Red env m phi d major out.
Theorem major_noneta : forall major out,majorToCtor mode r env d recName rules major=ret out ->
  SourceClaims.Red env m phi d major out.
Proof.
  intros major out h;unfold majorToCtor in h.
  destruct(isCtorApp env major);[inversion h;apply SourceReduction.refl|].
  destruct rules as[|rl rest];[inversion h;apply SourceReduction.refl|].
  destruct rest;[|inversion h;apply SourceReduction.refl].
  destruct(Env_find env(rr_ctor rl))as[ci|];[|inversion h;apply SourceReduction.refl].
  destruct ci as[cv|cv value hint|cv|cv caps|cv np nf|cv mi rp rs];try(inversion h;apply SourceReduction.refl).
  destruct(getAppFn(piResult(cv_type cv)))as[i|i ty|u|T us|f a|A b|A B|A v b|lit|sn idx sub];try(inversion h;apply SourceReduction.refl).
  destruct(Env_find env T)as[ci|];[|inversion h;apply SourceReduction.refl].
  destruct ci as[cvT|cvT value hint|cvT|cvT caps|cvT np' nf'|cvT mi rp rs];try(inversion h;apply SourceReduction.refl).
  destruct(rr_k rl)eqn:hk.
  - apply bind_ok in h as[tm[hi h]];apply bind_ok in h as[tmaj[hw h]].
    destruct(getAppFn tmaj);try(inversion h;apply SourceReduction.refl).
    destruct(Name_eqb n T && (length(cv_lparams cv)=?length l));[|inversion h;apply SourceReduction.refl].
    destruct(np <=? length(getAppArgs tmaj));[eapply fabrication;exact h|inversion h;apply SourceReduction.refl].
  - rewrite(no_eta rl(or_introl eq_refl))in h.
    destruct(Name_eqb T andName);[|inversion h;apply SourceReduction.refl].
    apply bind_ok in h as[tm[hi h]];apply bind_ok in h as[tmaj[hw h]].
    destruct(getAppFn tmaj);try(inversion h;apply SourceReduction.refl).
    destruct(Name_eqb n T && (length(getAppArgs tmaj)=?np) &&
      (length(cv_lparams cv)=?length l) && andRescueSlots env(rr_ctor rl)np l);
      [eapply fabrication;exact h|inversion h;apply SourceReduction.refl].
Qed.
Theorem prepare_noneta : forall major out,prepareMajor mode r env d recName rules major=ret out ->
  SourceClaims.Red env m phi d major out.
Proof.
  intros major out h;unfold prepareMajor in h;destruct(recRuleK rules).
  - apply bind_ok in h as[k[hk h]];destruct(isCtorApp env k).
    + eapply SourceReduction.trans;[apply major_noneta;exact hk|apply literal;exact h].
    + inversion h;subst;apply major_noneta;exact hk.
  - apply bind_ok in h as[e[he h]].
    assert(hr:SourceClaims.Red env m phi d major e).
    { destruct(isStrLit major);[inversion he;apply SourceReduction.refl|apply major_noneta;exact he]. }
    destruct(isCtorApp env e);[inversion h;subst;exact hr|].
    apply bind_ok in h as[e0[h0 h]];apply bind_ok in h as[e1[h1 h]].
    eapply SourceReduction.trans;[exact hr|].
    eapply SourceReduction.trans;[apply whnf_calls;exact h0|].
    eapply SourceReduction.trans;[apply literal;exact h1|apply major_noneta;exact h].
Qed.
End Preparation.
End SourceMajorPreparation.
Print Assumptions SourceMajorPreparation.prepare_noneta.
