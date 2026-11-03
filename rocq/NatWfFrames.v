(** Finite syntax invariants of all actual WF characteristic clauses,
    preserved by pre-insertion self-substitution. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Semantics CoreNative CoreLiterals BlockInstall BlockPositivity MajorPreparation
  OpenTyping SourceFrame SourceConstants SourceReduction NatOperationChecks NatSubstitution
  NatEquationContext NatWfChecks NatWfSubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfFrames.
Import CoreNative CoreLiterals BlockInstallation BlockPositivity MajorPreparation OpenTyping SourceFrame
  NatOperationChecks NatEquationContext NatWfChecks.
Fixpoint fragment e := match e with
  | EFVar i ty=>(i <? 2) && eqExpr ty natTy
  | EConst _ _=>true
  | EApp f a=>fragment f && fragment a | _=>false end.
Lemma spec : forall e, fragment e=true -> Frame 2 e /\ NatLeaves e.
Proof.
  induction e as [i|i ty ih|u|c us|f ihf a iha|A ihA b ihb|A ihA B ihB|A ihA v ihv b ihb|lit|sn i e ih];
    intro h; try discriminate.
  - cbn [fragment] in h; apply andb_true_iff in h as [hi ht]; apply eqExpr_true in ht; subst ty; split.
    + unfold Frame,LeavesBounded,WScoped; cbn [wscopedB bvarBound fvarLeaves natTy].
      rewrite hi; split; [reflexivity|split; [reflexivity|intros l [hl|hl]; [inversion hl; reflexivity|contradiction]]].
    + intros j T hl; cbn [fvarLeaves natTy] in hl; destruct hl as [hl|hl]; [inversion hl; subst; split; [apply Nat.ltb_lt; exact hi|reflexivity]|contradiction].
  - split; [apply SourceConstants.closed_frame; reflexivity|intros j T hl; contradiction].
  - apply andb_true_iff in h as [hf ha]; destruct (ihf hf) as [hff hlf], (iha ha) as [hfa hla]; split.
    + apply SourceReduction.frame_app; auto.
    + intros j T hl; cbn [fvarLeaves] in hl; apply in_app_iff in hl; destruct hl; auto.
Qed.
Definition statementOK c stmt :=
  forallb (fun e=>fragment e && NatWfSubstitution.fragment c e) (fst stmt) &&
  fragment (snd stmt) && NatWfSubstitution.fragment c (snd stmt) &&
  ((length (fst stmt)=?1) || (length (fst stmt)=?2)).
Theorem all_statements : forall c, Name_mem c natOpWfNames=true ->
  forallb (statementOK c) (divModCertStmts c)=true.
Proof.
  intros c hc; unfold natOpWfNames,natDivModNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c; vm_compute; reflexivity.
Qed.
Theorem statement : forall c stmt, Name_mem c natOpWfNames=true -> In stmt (divModCertStmts c) ->
  Forall (fun e=>Frame 2 e /\ NatLeaves e /\ NatWfSubstitution.fragment c e=true) (fst stmt) /\
  (Frame 2 (snd stmt) /\ NatLeaves (snd stmt) /\ NatWfSubstitution.fragment c (snd stmt)=true) /\
  (length (fst stmt)=1 \/ length (fst stmt)=2).
Proof.
  intros c stmt hc hi; pose proof (all_statements c hc) as h; apply forallb_forall with (x:=stmt) in h; [|exact hi].
  unfold statementOK in h; repeat rewrite andb_true_iff in h; destruct h as [[[hh he] hf] hl].
  split.
  - apply Forall_forall; intros e hin; apply forallb_forall with (x:=e) in hh; [|exact hin].
    apply andb_true_iff in hh as [hfe hse]; destruct (spec e hfe); auto.
  - destruct (spec (snd stmt) he); split; [auto|].
    apply orb_true_iff in hl; destruct hl; [left|right]; apply Nat.eqb_eq; assumption.
Qed.
Lemma frame_mono : forall e d, 2<=d -> Frame 2 e -> Frame d e.
Proof. intros e d hd [hw hrest]; split; [eapply wscoped_mono; eauto|exact hrest]. Qed.
Lemma substituted : forall e c value, Frame 2 e -> NatLeaves e ->
  SourceConstants.ClosedWithParams [] value -> Frame 2 (substConst0 c value e) /\ NatLeaves (substConst0 c value e).
Proof.
  intros e c value he hl [_ [hf hb]]; split.
  - apply NatSubstitution.frame; [apply SourceConstants.closed_frame|]; assumption.
  - unfold NatLeaves; rewrite NatSubstitution.leaves by exact hf; exact hl.
Qed.
End NatWfFrames.
Print Assumptions NatWfFrames.statement.
