(** Structural recurrence equations have exactly the two Nat leaves and
    the monomorphic application fragment required by certificate transport. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Semantics CoreLiterals BlockInstall BlockPositivity MajorPreparation OpenTyping
  SourceFrame SourceConstants SourceReduction NatOperationChecks NatSubstitution
  NatEquationContext.
Import ListNotations.
Unset Implicit Arguments.
Module NatEquationFragment.
Import CoreLiterals BlockInstallation BlockPositivity MajorPreparation OpenTyping SourceFrame NatOperationChecks NatEquationContext.
Fixpoint fragment e := match e with
  | EFVar i ty=>(i <? 2) && eqExpr ty natTy
  | EConst _ []=>true
  | EApp f a=>fragment f && fragment a | _=>false end.
Theorem spec : forall e, fragment e=true ->
  NatSubstitution.monoShallow e=true /\ Frame 2 e /\ NatLeaves e.
Proof.
  induction e as [i|i ty ih|u|c us|f ihf a iha|A ihA b ihb|A ihA B ihB|A ihA v ihv b ihb|lit|sn i e ih];
    intro h; try discriminate.
  - cbn [fragment] in h; apply andb_true_iff in h as [hi ht]; apply eqExpr_true in ht; subst ty.
    split; [reflexivity|split].
    + unfold Frame,LeavesBounded,WScoped; cbn [wscopedB bvarBound fvarLeaves natTy].
      rewrite hi; split; [reflexivity|split; [reflexivity|intros l [hl|hl]; [inversion hl; reflexivity|contradiction]]].
    + intros j T hl; cbn [fvarLeaves natTy] in hl; destruct hl as [hl|hl]; [inversion hl; subst; split; [apply Nat.ltb_lt; exact hi|reflexivity]|contradiction].
  - destruct us; [|discriminate]; split; [reflexivity|split].
    + apply SourceConstants.closed_frame; reflexivity.
    + intros j T hl; contradiction.
  - apply andb_true_iff in h as [hf ha].
    destruct (ihf hf) as [hmf [hff hlf]], (iha ha) as [hma [hfa hla]].
    split; [cbn [NatSubstitution.monoShallow]; rewrite hmf,hma; reflexivity|split].
    + apply SourceReduction.frame_app; auto.
    + intros j T hl; cbn [fvarLeaves] in hl; apply in_app_iff in hl; destruct hl; auto.
Qed.
Theorem equations : forall c,
  Forall (fun ab=>fragment (fst ab) && fragment (snd ab)=true) (natOpEquations 0 c).
Proof.
  intro c; unfold natOpEquations.
  repeat match goal with |- context [if ?test then _ else _] => destruct test end;
    vm_compute; repeat constructor.
Qed.
Corollary equation_spec : forall c ab, In ab (natOpEquations 0 c) ->
  (NatSubstitution.monoShallow (fst ab)=true /\ Frame 2 (fst ab) /\ NatLeaves (fst ab)) /\
  (NatSubstitution.monoShallow (snd ab)=true /\ Frame 2 (snd ab) /\ NatLeaves (snd ab)).
Proof.
  intros c ab hi; pose proof (equations c) as h.
  apply Forall_forall with (x:=ab) in h; [|exact hi].
  apply andb_true_iff in h as [ha hb]; split; apply spec; assumption.
Qed.
End NatEquationFragment.
Print Assumptions NatEquationFragment.equation_spec.
