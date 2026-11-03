(** Exact runtime/type/installation Nat guards survive lookup-preserving
    extensions. No native meaning is assigned merely by this syntactic fact. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax Semantics CoreLiterals CoreNative
  SourceCapabilities NatOperationChecks.
Import ListNotations.
Unset Implicit Arguments.
Module NatOperationGrowth.
Import CoreLiterals CoreNative SourceCapabilities NatOperationChecks.
Lemma mono : forall env env' c T, LookupExt env env' ->
  monoConstType (Env_find env c) T=true -> monoConstType (Env_find env' c) T=true.
Proof. intros env env' c T hg h; exact (check_preserved env env' (fun ci=>monoConstType ci T) c hg eq_refl h). Qed.
Lemma cod : forall env env' c ty, LookupExt env env' ->
  natOpCod env c ty=true -> natOpCod env' c ty=true.
Proof.
  intros env env' c ty hg h; unfold natOpCod in *.
  destruct (Name_eqb c natBeqName || Name_eqb c natBleName); [|exact h].
  apply andb_true_iff in h as [he hm]; apply andb_true_iff; split; [exact he|eapply mono; eassumption].
Qed.
Lemma type_pin : forall env env' c ty, LookupExt env env' ->
  natOpTyPinned env c ty=true -> natOpTyPinned env' c ty=true.
Proof.
  intros env env' c ty hg h; unfold natOpTyPinned in *.
  destruct (Name_eqb c natPredName); destruct ty; try discriminate.
  - apply andb_true_iff in h as [ha hb]; apply andb_true_iff; split; [exact ha|eapply cod; eassumption].
  - destruct ty2; try discriminate.
    apply andb_true_iff in h as [ha hb]; apply andb_true_iff; split; [exact ha|eapply cod; eassumption].
Qed.
Lemma stored_pin : forall env env' c, LookupExt env env' ->
  natOpStoredOk env c=true -> natOpStoredOk env' c=true.
Proof.
  intros env env' c hg h; unfold natOpStoredOk in *.
  destruct (Env_find env c) as [ci|] eqn:hf; [|discriminate]; rewrite (hg c ci hf).
  destruct ci; try discriminate; apply andb_true_iff in h as [hl ht]; apply andb_true_iff; split; [exact hl|eapply type_pin; eassumption].
Qed.
Lemma stored : forall env env' c, LookupExt env env' ->
  natOpStored env c=true -> natOpStored env' c=true.
Proof.
  intros env env' c hg h; unfold natOpStored in *.
  destruct (Env_find env c) as [ci|] eqn:hf; [|discriminate]; rewrite (hg c ci hf); exact h.
Qed.
Lemma guard : forall env env' c, LookupExt env env' ->
  natOpGuard env c=true -> natOpGuard env' c=true.
Proof.
  intros env env' c hg h; unfold natOpGuard in *.
  apply andb_true_iff in h as [h hb]; apply andb_true_iff in h as [hn hd].
  apply andb_true_iff; split; [apply andb_true_iff; split|].
  - eapply nat_preserved; eassumption.
  - apply forallb_forall; intros n hi; apply forallb_forall with (x:=n) in hd; [|exact hi].
    destruct (Env_find env n) as [ci|] eqn:hf; [|discriminate]; rewrite (hg n ci hf); exact hd.
  - destruct (Name_eqb c natBeqName || Name_eqb c natBleName || Name_mem c natDivModNames); [|reflexivity].
    apply andb_true_iff in hb as [ht hf]; apply andb_true_iff; split; eapply mono; eassumption.
Qed.
Lemma dependencies : forall env env' c, LookupExt env env' ->
  forallb (natOpStoredOk env) (natOpDeps c)=true ->
  forallb (natOpStoredOk env') (natOpDeps c)=true.
Proof.
  intros env env' c hg h; apply forallb_forall; intros n hi.
  apply forallb_forall with (x:=n) in h; [|exact hi]; eapply stored_pin; eassumption.
Qed.
End NatOperationGrowth.
Print Assumptions NatOperationGrowth.guard.
