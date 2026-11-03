(** The actual Nat offset comparison, including mixed literal/constructor
    forms. The environment capability ties literal well-formedness to the
    installed source Nat signature pins. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BlockInstall
  CoreLiterals CoreReduction CoreDefEq SourceClaims SourceReduction SourceDefEq SourceLiteral LiteralSound.
Import ListNotations.
Unset Implicit Arguments.
Module SourceOffset.
Import BlockInstallation CoreLiterals CoreReduction CoreDefEq.
Section Offset.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Hypothesis nat_capability : natLit_wf env -> natLitSupported env=true.
Lemma nat_expansion : forall d n, SourceClaims.Red env m phi d (ELit (LitNat n)) (natLitToConstructor n).
Proof.
  intros d n; destruct (SourceLiteral.nat_closed n) as [hc hb]; apply SourceLiteral.closed_red;
    [reflexivity|exact hc|exact hb|].
  intros gamma rho hs hw hn; exact (@LiteralSound.nat_expansion_sound V ST env m phi gamma n (nat_capability hw) rho hs hw hn).
Qed.
Lemma zero_shape : forall e, isNatZero e=true -> e=ELit (LitNat 0) \/ e=EConst natZeroName [].
Proof.
  intros e h; destruct e; try discriminate.
  - destruct l; try discriminate; cbn [isNatZero] in h; apply Name_eqb_eq in h; subst; auto.
  - destruct l; try discriminate; destruct n; try discriminate; auto.
Qed.
Lemma zero_reduction : forall d e, isNatZero e=true -> SourceClaims.Red env m phi d e (EConst natZeroName []).
Proof.
  intros d e h; destruct (zero_shape e h) as [he|he]; subst e; [exact (nat_expansion d 0)|apply SourceReduction.refl].
Qed.
Lemma pred_reduction : forall d e x, natPred e=Some x ->
  SourceClaims.Red env m phi d e (EApp (EConst natSuccName []) x).
Proof.
  intros d e x h; destruct e; try discriminate.
  - destruct e1; try discriminate; destruct l; try discriminate.
    cbn [natPred] in h; destruct (Name_eqb n natSuccName) eqn:hn; try discriminate.
    apply Name_eqb_eq in hn; subst; inversion h; subst; apply SourceReduction.refl.
  - destruct l; try discriminate; destruct n; try discriminate; inversion h; subst.
    exact (nat_expansion d (S n)).
Qed.
Variable r : Calls.
Hypothesis defeq_calls : forall d a b, defeq r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Theorem comparison : forall d a b, defeqOffset r env d a b=ret (Some true) -> SourceClaims.DefEq env m phi d a b.
Proof.
  intros d a b h; unfold defeqOffset in h; destruct (isNatZero a && isNatZero b) eqn:hz.
  - apply andb_true_iff in hz as [ha hb].
    apply SourceDefEq.redL with (a':=EConst natZeroName []); [apply zero_reduction; exact ha|].
    apply SourceDefEq.redR with (b':=EConst natZeroName []); [apply zero_reduction; exact hb|apply SourceDefEq.refl].
  - destruct (isLit a && isLit b); [discriminate|].
    destruct (natPred a) as [x|] eqn:ha; [|discriminate].
    destruct (natPred b) as [y|] eqn:hb; [|discriminate].
    apply bind_ok in h as [ok [he h]]; inversion h; subst ok.
    apply SourceDefEq.redL with (a':=EApp (EConst natSuccName []) x); [apply pred_reduction; exact ha|].
    apply SourceDefEq.redR with (b':=EApp (EConst natSuccName []) y); [apply pred_reduction; exact hb|].
    apply SourceDefEq.application; [apply SourceDefEq.refl|apply defeq_calls; exact he].
Qed.
End Offset.
End SourceOffset.
Print Assumptions SourceOffset.comparison.
