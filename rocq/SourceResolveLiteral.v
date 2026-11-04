(** Literal constructor conversion retains all raw source name guards. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreLiteralGuards CoreLiterals CoreReduction SourceResolveSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceResolveLiteral.
Import BlockInstallation CoreLiterals SourceResolveSyntax.
Lemma nat_guard:forall env,natLitSupported env=true->forall n,R env(ELit(LitNat n)).
Proof.
  intros env h n;unfold natLitSupported in h;repeat rewrite andb_true_iff in h;destruct h as[[hn hz]hs].
  unfold R;cbn[constsResolve forallb];unfold resolved;
    destruct(Env_find env natName);[|discriminate];destruct(Env_find env natZeroName);[|discriminate];
    destruct(Env_find env natSuccName);[reflexivity|discriminate].
Qed.
Lemma nat_head:forall env,natLitSupported env=true->resolved env natName=true.
Proof. intros env h;pose proof(nat_guard env h 0)as hg;exact(proj1(forallb_forall _ _)hg natName(or_introl eq_refl)). Qed.
Lemma string_head:forall env,strLitSupported env=true->resolved env stringName=true.
Proof. intros env h;unfold strLitSupported in h;repeat rewrite andb_true_iff in h;unfold resolved;destruct(Env_find env stringName);[reflexivity|cbn[stringTyOk monoConstType]in h;tauto]. Qed.
Lemma nat_constructor:forall env n,R env(ELit(LitNat n))->R env(natLitToConstructor n).
Proof.
  intros env n h;assert(names:forall c,In c[natName;natZeroName;natSuccName]->resolved env c=true)
    by(intros c hc;exact(proj1(forallb_forall _ _)h c hc)).
  destruct n;[apply names;simpl;tauto|apply app;split;[apply names;simpl;tauto|exact h]].
Qed.
Lemma string_constructor:forall env s,R env(ELit(LitStr s))->R env(strLitToConstructor s).
Proof.
  intros env s h;unfold strLitToConstructor;apply app;split.
  - change(resolved env stringOfListName=true);exact(proj1(forallb_forall _ _)h stringOfListName ltac:(unfold InductiveBlocks.litGuardNames;simpl;tauto)).
  - assert(names:forall c,In c InductiveBlocks.litGuardNames->resolved env c=true)by(intros c hc;exact(proj1(forallb_forall _ _)h c hc)).
    clear h;induction s;unfold R in *;cbn[charListToConstructor];cbn[constsResolve forallb];repeat rewrite andb_true_iff;repeat split;
      try exact IHs;apply names;unfold InductiveBlocks.litGuardNames;simpl;tauto.
Qed.
Section Calls.
Variables(env:Env)(r:CoreReduction.Calls).
Hypothesis calls:Calls env r.
Theorem major:forall d e v,R env e->litMajorToCtor(CoreReduction.checkerOps r)env d e=ret v->R env v.
Proof.
  intros d e v he hr;destruct e;cbn[litMajorToCtor litToCtorIfNat]in hr;try solve[inversion hr;subst;exact he].
  destruct l;cbn[litMajorToCtor litToCtorIfNat]in hr.
  - destruct(natLitSupported env);inversion hr;subst;[apply nat_constructor|];exact he.
  - destruct(strLitSupported env);[eapply normal;[exact calls|apply string_constructor;exact he|exact hr]|inversion hr;subst;exact he].
Qed.
Theorem projection:forall d e v,R env e->projLitToCtor(CoreReduction.checkerOps r)env d e=ret v->R env v.
Proof.
  intros d e v he hr;destruct e;cbn[projLitToCtor]in hr;try solve[inversion hr;subst;exact he].
  destruct l;cbn[projLitToCtor]in hr;[inversion hr;subst;exact he|].
  destruct(strLitSupported env);[eapply normal;[exact calls|apply string_constructor;exact he|exact hr]|inversion hr;subst;exact he].
Qed.
End Calls.
End SourceResolveLiteral.
Print Assumptions SourceResolveLiteral.major.
Print Assumptions SourceResolveLiteral.projection.
