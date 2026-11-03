(** Concrete loop layout rules. The body, fuel block, and loop continuation
    are ordinary instruction contracts; all label and jump control flow is
    discharged here from Host's actual executable addresses. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool micromega.Lia.
From ConLeche Require Import X64 X64Parse X64Layout X64Hoare X64BranchHoare X64JumpHoare X64ShortCircuit.
Import ListNotations X64 X64Parse X64Layout X64Hoare X64BranchHoare X64JumpHoare X64ShortCircuit.
Set Implicit Arguments.
Open Scope list_scope.
Module X64WhileHoare.
Definition whileCode condition body fuel head finish :=
  [Label head]++condition++body++fuel++[Instruction (Jump head);Label finish].
Lemma while_finish_address p (h:Host p) k condition body fuel head finish :
  Segment p k (whileCode condition body fuel head finish) ->
  labels (hostExecutable h) finish=addrOf h (k+List.length (whileCode condition body fuel head finish)).
Proof.
  intro C; unfold whileCode in *; change [Instruction (Jump head);Label finish] with ([Instruction (Jump head)]++[Label finish]) in *.
  rewrite !app_assoc in C|-*; apply end_label_address; exact C.
Qed.
Lemma while_head_address p (h:Host p) k condition body fuel head finish :
  Segment p k (whileCode condition body fuel head finish) ->
  labels (hostExecutable h) head=addrOf h k.
Proof.
  intro C; unfold whileCode in C; cbn [app] in C.
  rewrite (segment_label h C),(@labelSizeZero p h k head (segment_head C)); reflexivity.
Qed.
Theorem while_false condition body fuel head finish P Q :
  BranchTriple condition finish true P Q -> Triple (whileCode condition body fuel head finish) P Q.
Proof.
  intros Cond p h k d K C Pre Next; pose proof (@while_finish_address p h k condition body fuel head finish C) as End.
  unfold whileCode in C; cbn [app] in C.
  rewrite <-(@labelSizeZero p h k head (segment_head C)).
  eapply Cond; [eapply segment_app_left; exact (segment_tail C)|exact Pre|].
  intros t Q0; rewrite End; apply Next,Q0.
Qed.
Theorem while_condition_exit condition body fuel head finish target P Q :
  BranchTriple condition target true P Q ->
  BranchTriple (whileCode condition body fuel head finish) target true P Q.
Proof.
  intros Cond p h k d K C Pre Next; unfold whileCode in C; cbn [app] in C.
  rewrite <-(@labelSizeZero p h k head (segment_head C)).
  eapply Cond; [eapply segment_app_left; exact (segment_tail C)|exact Pre|exact Next].
Qed.
Theorem while_body_exit condition body fuel head finish target P Q R :
  BranchTriple condition finish false P Q -> BranchTriple body target true Q R ->
  BranchTriple (whileCode condition body fuel head finish) target true P R.
Proof.
  intros Cond Body p h k d K C Pre Next; unfold whileCode in C; cbn [app] in C.
  pose proof (@segment_app_right p (Datatypes.S k) condition _ (segment_tail C)) as AfterCond.
  rewrite <-(@labelSizeZero p h k head (segment_head C)).
  eapply Cond; [eapply segment_app_left; exact (segment_tail C)|exact Pre|].
  intros dc Qc; eapply Body; [eapply segment_app_left; exact AfterCond|exact Qc|exact Next].
Qed.
Theorem while_body_break condition body fuel head finish P Q R :
  BranchTriple condition finish false P Q -> BranchTriple body finish true Q R ->
  Triple (whileCode condition body fuel head finish) P R.
Proof.
  intros Cond Body p h k d K C Pre Next.
  pose proof (@while_body_exit condition body fuel head finish finish P Q R Cond Body) as Exit.
  eapply Exit; [exact C|exact Pre|]. intros t R0; rewrite (@while_finish_address p h k condition body fuel head finish C); apply Next,R0.
Qed.
Theorem while_fuel_exit condition body fuel head finish target P Q R T :
  BranchTriple condition finish false P Q -> Triple body Q R -> BranchTriple fuel target true R T ->
  BranchTriple (whileCode condition body fuel head finish) target true P T.
Proof.
  intros Cond Body Fuel p h k d K C Pre Next; unfold whileCode in C; cbn [app] in C.
  pose proof (@segment_app_right p (Datatypes.S k) condition _ (segment_tail C)) as AfterCond.
  pose proof (@segment_app_right p (Datatypes.S k+List.length condition) body _ AfterCond) as AfterBody.
  rewrite <-(@labelSizeZero p h k head (segment_head C)).
  eapply Cond; [eapply segment_app_left; exact (segment_tail C)|exact Pre|].
  intros dc Qc; eapply Body; [eapply segment_app_left; exact AfterCond|exact Qc|].
  intros db Rb; eapply Fuel; [eapply segment_app_left; exact AfterBody|exact Rb|exact Next].
Qed.
Theorem while_iteration p (h:Host p) k condition body fuel head finish P Q R T d K :
  Segment p k (whileCode condition body fuel head finish) ->
  BranchTriple condition finish false P Q -> Triple body Q R -> Triple fuel R T -> P d ->
  (forall t,T t -> Eventually (hostExecutable h) K (State t (addrOf h k))) ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros C Cond Body Fuel Pre Again; pose proof (@while_head_address p h k condition body fuel head finish C) as Head.
  unfold whileCode in C; cbn [app] in C.
  pose proof (@segment_app_right p (Datatypes.S k) condition _ (segment_tail C)) as AfterCond.
  pose proof (@segment_app_right p (Datatypes.S k+List.length condition) body _ AfterCond) as AfterBody.
  pose proof (@segment_app_right p (Datatypes.S k+List.length condition+List.length body) fuel _ AfterBody) as Back.
  rewrite <-(@labelSizeZero p h k head (segment_head C)) at 1.
  eapply Cond; [eapply segment_app_left; exact (segment_tail C)|exact Pre|].
  intros dc Qc; eapply Body; [eapply segment_app_left; exact AfterCond|exact Qc|].
  intros db Rb; eapply Fuel; [eapply segment_app_left; exact AfterBody|exact Rb|].
  intros df Tf; eapply ev_instruction; [eapply segment_instruction; exact Back|].
  cbn [interp All]; rewrite Head; apply Again,Tf.
Qed.
Print Assumptions while_iteration.
End X64WhileHoare.
