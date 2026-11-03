(** Literal capabilities persist through actual fresh declaration growth.
    In particular Nat offset comparison needs no extra signature hypothesis
    in an environment grown from the installed source Nat block. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BasisSyntax
  CoreLiterals EnvironmentGrowth.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCapabilities.
Import CoreLiterals.
Definition LookupExt env env' := forall n ci,
  Env_find env n=Some ci -> Env_find env' n=Some ci.
Lemma check_preserved : forall env env' (test : option ConstantInfo -> bool) n,
  LookupExt env env' -> test None=false ->
  test (Env_find env n)=true -> test (Env_find env' n)=true.
Proof.
  intros env env' test n hg hn ht; destruct (Env_find env n) as [ci|] eqn:hf.
  - rewrite (hg n ci hf); exact ht.
  - rewrite hn in ht; discriminate.
Qed.
Theorem nat_preserved : forall env env', LookupExt env env' ->
  natLitSupported env=true -> natLitSupported env'=true.
Proof.
  intros env env' hg h; unfold natLitSupported in *.
  repeat rewrite andb_true_iff in *; destruct h as [[hi hz] hs]; repeat split.
  all: eapply check_preserved; [exact hg|reflexivity|eassumption].
Qed.
Theorem string_preserved : forall env env', LookupExt env env' ->
  strLitSupported env=true -> strLitSupported env'=true.
Proof.
  intros env env' hg h; unfold strLitSupported in *.
  repeat rewrite andb_true_iff in *; destruct h as [[[[[[[hn hs] hsl] hl] hnil] hcons] hc] hcn].
  repeat split; [eapply nat_preserved; eassumption| | | | | | | ].
  all: eapply check_preserved; [exact hg|reflexivity|eassumption].
Qed.
Section Growth.
Context {V : Type} `{ST : SetTheory V}.
Lemma growth_lookups : forall env (cv : Name -> (Name -> nat) -> V) env' (cv' : Name -> (Name -> nat) -> V),
  EnvironmentGrowth.Grows env cv env' cv' -> LookupExt env env'.
Proof.
  intros env cv env' cv' hg n ci hf;
    exact (proj1 (EnvironmentGrowth.grows_find_value hg n hf)).
Qed.
Theorem installed_nat : forall base (cv : Name -> (Name -> nat) -> V) env' (cv' : Name -> (Name -> nat) -> V),
  EnvironmentGrowth.Grows (BasisSyntax.natInstalledEnv base) cv env' cv' ->
  natLitSupported env'=true.
Proof.
  intros base cv env' cv' hg; eapply nat_preserved;
    [eapply growth_lookups; exact hg|apply installed_nat_supported].
Qed.
Theorem offset_capability : forall base (cv : Name -> (Name -> nat) -> V) env' (cv' : Name -> (Name -> nat) -> V),
  EnvironmentGrowth.Grows (BasisSyntax.natInstalledEnv base) cv env' cv' ->
  natLit_wf env' -> natLitSupported env'=true.
Proof. intros base cv env' cv' hg hw; exact (installed_nat base cv env' cv' hg). Qed.
End Growth.
End SourceCapabilities.
Print Assumptions SourceCapabilities.string_preserved.
Print Assumptions SourceCapabilities.offset_capability.
