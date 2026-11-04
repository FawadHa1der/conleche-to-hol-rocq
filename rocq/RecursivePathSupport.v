(** A guard on the retained closed normal field controls every recursive
    path domain and result index used by graph recursion. The proof uses
    exact binder closing, so removed free-variable annotations do not need
    an unjustified inverse substitution law. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono
  FlatTeleAcc FlatBlockAccess FieldInvariants FlatFieldTelescope TelescopeRecursiveCalls
  ReadNameSupport ResolvedBlockValues DeclaredValueLevels DatumDeclaredLevels.
Import ListNotations.
Unset Implicit Arguments.
Module RecursivePathSupport.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping.
Section Guard.
Variable guard:Expr->bool.
Hypothesis pi_guard:forall a b,guard(EForall a b)=guard a&&guard b.
Hypothesis app_guard:forall a b,guard(EApp a b)=guard a&&guard b.
Theorem path_guard:forall ctx dep nf ds leaf,FlatFieldTelescope.Path ctx dep nf ds leaf->
  guard(readAt dep nf)=true->
  Forall(fun e=>guard e=true)(FlatTelescopeAccessibility.readFields dep ds) /\
  guard(readAt(dep+length ds)leaf)=true.
Proof.
  intros ctx dep nf ds leaf hp;induction hp;intro hg.
  - split;[constructor|cbn[length];rewrite Nat.add_0_r;exact hg].
  - change(guard(EForall(readAt dep a)(closeN dep 1(abstract1 nf dep 0)))=true)in hg.
    rewrite closeN_abstract1 in hg by exact(proj1 H0).
    rewrite pi_guard in hg;apply andb_true_iff in hg as[ha hn].
    destruct(IHhp hn)as[hds hl];split;[constructor;assumption|cbn[length];replace(dep+S(length ds))with(S dep+length ds)by lia;exact hl].
Qed.
Theorem arguments_guard:forall e,guard e=true->Forall(fun a=>guard a=true)(getAppArgs e).
Proof.
  induction e;intro hg;cbn[getAppArgs];try constructor.
  rewrite app_guard in hg;apply andb_true_iff in hg as[hf ha];apply Forall_app;split;[apply IHe1;exact hf|constructor;[exact ha|constructor]].
Qed.
Theorem path_arguments:forall ctx dep nf ds leaf,FlatFieldTelescope.Path ctx dep nf ds leaf->
  guard(readAt dep nf)=true->
  Forall(fun e=>guard e=true)(FlatTelescopeAccessibility.readFields dep ds) /\
  Forall(fun e=>guard e=true)(map(readAt(dep+length ds))(getAppArgs leaf)).
Proof.
  intros ctx dep nf ds leaf hp hg;destruct(path_guard ctx dep nf ds leaf hp hg)as[hds hl];split;[exact hds|].
  pose proof(arguments_guard(readAt(dep+length ds)leaf)hl)as ha.
  unfold readAt in ha;rewrite DatumDeclaredLevels.getAppArgs_closeN in ha;exact ha.
Qed.
End Guard.
Theorem resolved_path:forall env ctx dep nf ds leaf,FlatFieldTelescope.Path ctx dep nf ds leaf->
  ReadNameSupport.resolves env(readAt dep nf)=true->
  ResolvedBlockValues.FieldsResolve env(FlatTelescopeAccessibility.readFields dep ds) /\
  ResolvedBlockValues.FieldsResolve env(map(readAt(dep+length ds))(getAppArgs leaf)).
Proof.
  intros env ctx dep nf ds leaf hp hg.
  destruct(path_arguments(ReadNameSupport.resolves env)ltac:(reflexivity)ltac:(reflexivity)ctx dep nf ds leaf hp hg)as[hd hl].
  split;intros e he;[eapply Forall_forall in hd|eapply Forall_forall in hl];eauto.
Qed.
Theorem defined_path:forall ks ctx dep nf ds leaf,FlatFieldTelescope.Path ctx dep nf ds leaf->
  allLevelParamsDefined ks(readAt dep nf)=true->
  DeclaredValueLevels.FieldsDefined ks(FlatTelescopeAccessibility.readFields dep ds) /\
  DeclaredValueLevels.FieldsDefined ks(map(readAt(dep+length ds))(getAppArgs leaf)).
Proof.
  intros ks ctx dep nf ds leaf hp hg.
  destruct(path_arguments(allLevelParamsDefined ks)ltac:(reflexivity)ltac:(reflexivity)ctx dep nf ds leaf hp hg)as[hd hl].
  split;intros e he;[eapply Forall_forall in hd|eapply Forall_forall in hl];eauto.
Qed.
Lemma normal_field:forall ctx d l nf,nth_error(FlatBlockAccessibility.datumNormals d)l=Some nf->
  In(readAt(hiAt ctx 0+l)nf)(FlatBlockAccessibility.normalFields ctx d).
Proof.
  intros ctx d l nf hn;unfold FlatBlockAccessibility.normalFields.
  pose proof(ConstructorFieldInvariants.readFields_nth _(hiAt ctx 0)_ _ hn)as h;
    apply nth_error_In in h;exact h.
Qed.
End RecursivePathSupport.
Print Assumptions RecursivePathSupport.resolved_path.
Print Assumptions RecursivePathSupport.defined_path.
