(** The exact compiler WF check supplies the read bounds used by partial
    function initialization, and its frame bound fits concrete word space. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTemps AguaLDefAssign AguaLDefAssignEntry AguaLCompilerWF.
Import ListNotations X64Words AguaLTemps AguaLDefAssign AguaLDefAssignEntry AguaLCompilerWF.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLWFReads.
Theorem exprWF_reads nl t e : exprWF nl t e=true -> forall x,In x (exprRV e) -> x<nl.
Proof.
  induction e; cbn [exprWF exprRV]; intros WF x Read; try contradiction;
    repeat rewrite andb_true_iff in WF; repeat rewrite in_app_iff in Read; try solve [intuition eauto].
  destruct Read as [Eq|No]; [subst x; apply Nat.ltb_lt,WF|contradiction].
Qed.
Theorem condWF_reads nl t c : condWF nl t c=true -> forall x,In x (condRV c) -> x<nl.
Proof.
  induction c; cbn [condWF condRV]; intros WF x Read; repeat rewrite andb_true_iff in WF;
    repeat rewrite in_app_iff in Read; intuition (eauto using exprWF_reads).
Qed.
Theorem warrWF_reads nl t a : warrWF nl t a=true -> forall x,In x (warrRV a) -> x<nl.
Proof.
  destruct a; cbn [warrWF warrRV]; intros WF x Read; [contradiction|].
  repeat rewrite andb_true_iff in WF; intuition (eauto using exprWF_reads).
Qed.
Lemma operandWF_reads nl t e : operandWF nl t e=true -> forall x,In x (exprRV e) -> x<nl.
Proof. intro WF; apply (@exprWF_reads nl t e); exact (proj2 (@operandWF_parts nl t e WF)). Qed.
Lemma argsWF_reads nl t es : forallb (exprWF nl t) es=true -> forall x,In x (flat_map exprRV es) -> x<nl.
Proof.
  intros WF x Read; apply in_flat_map in Read; destruct Read as [e [Member Read]].
  apply forallb_forall with (x:=e) in WF; [eapply exprWF_reads; [exact WF|exact Read]|exact Member].
Qed.
Theorem stmtWF_reads p nl t s : stmtWF p nl t s=true -> forall x,In x (stmtRV s) -> x<nl.
Proof.
  induction s; cbn [stmtWF stmtRV]; intros WF x Read; try contradiction;
    repeat rewrite andb_true_iff in WF; repeat rewrite in_app_iff in Read;
    intuition (eauto using exprWF_reads,condWF_reads,warrWF_reads,operandWF_reads,argsWF_reads).
Qed.
Theorem functionWF_reads p t fd : functionWF p t fd=true ->
  forall x,In x (stmtRV (AguaL.body fd)) -> x<AguaL.nlocals fd.
Proof. intro WF; apply stmtWF_reads with (p:=p) (t:=t); exact (proj1 (proj2 (@functionWF_parts p t fd WF))). Qed.
Theorem functionWF_needZero p t fd : functionWF p t fd=true ->
  forall x,In x (needZero (AguaL.nparams fd) (AguaL.body fd)) -> x<AguaL.nlocals fd.
Proof. intro WF; apply needZero_bound; exact (@functionWF_reads p t fd WF). Qed.
Lemma maxOff_Z : Z.of_nat maxOff=268435456%Z.
Proof. unfold maxOff; rewrite Nat2Z.inj_pow; reflexivity. Qed.
Theorem functionWF_frame_fits p t fd : functionWF p t fd=true ->
  (8*Z.of_nat (frameWords fd)<wordModulus)%Z /\ (8*Z.of_nat (AguaL.nlocals fd)<=wordModulus)%Z.
Proof.
  intro WF; pose proof (proj2 (proj2 (@functionWF_parts p t fd WF))) as Bound.
  apply Nat2Z.inj_lt in Bound; rewrite Nat2Z.inj_add,Nat2Z.inj_mul,maxOff_Z in Bound.
  unfold frameWords in *; rewrite Nat2Z.inj_add in *; unfold wordModulus; lia.
Qed.
Print Assumptions functionWF_reads.
Print Assumptions functionWF_frame_fits.
End AguaLWFReads.
