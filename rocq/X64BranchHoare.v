(** Compositional Hoare rules for real branches and zero-width labels.
    Destinations are executable byte addresses supplied by Host. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare.
Set Implicit Arguments.
Module X64BranchHoare.
Definition BranchTriple code target (take : bool) (P Q : data -> Prop) :=
  forall p (h : Host p) k d K,Segment p k code -> P d ->
    (forall t,Q t -> Eventually (hostExecutable h) K
      (State t (if take then labels (hostExecutable h) target else addrOf h (k+List.length code)))) ->
    Eventually (hostExecutable h) K (State d (addrOf h k)).
Theorem branch_weaken code target take P P' Q Q' :
  (forall d,P' d -> P d) -> (forall d,Q d -> Q' d) ->
  BranchTriple code target take P Q -> BranchTriple code target take P' Q'.
Proof. intros HP HQ B p h k d K C H N; eapply B; eauto. Qed.
Theorem triple_branch a b target take P Q R : Triple a P Q ->
  BranchTriple b target take Q R -> BranchTriple (a++b) target take P R.
Proof.
  intros A B p h k d K C H N; eapply A; [eapply segment_app_left; exact C|exact H|].
  intros t T; eapply B; [eapply segment_app_right; exact C|exact T|].
  intros u U; specialize (N u U); rewrite List.length_app in N.
  destruct take; [exact N|]. replace (k+List.length a+List.length b)%nat with
    (k+(List.length a+List.length b))%nat by lia; exact N.
Qed.
Theorem triple_branch_bind a b target take P Q R : Triple a P Q ->
  (forall d,Q d -> BranchTriple b target take (fun t=>t=d) R) ->
  BranchTriple (a++b) target take P R.
Proof.
  intros A B; eapply triple_branch; [exact A|].
  intros p h k d K C H N; eapply B; [exact H|exact C|reflexivity|exact N].
Qed.
Theorem flags_branch cc target take P :
  BranchTriple [Instruction (JumpIf cc target)] target take
    (fun d=>P d /\ test cc (status d)=take) P.
Proof.
  intros p h k d K C [H T] N; eapply ev_branch; [eapply segment_instruction; exact C|].
  cbn [machine]; rewrite T; replace (Datatypes.S k) with (k+1)%nat by lia; apply N,H.
Qed.
Theorem prefix_flags_branch code cc target take P Q :
  Triple code P (fun d=>Q d /\ test cc (status d)=take) ->
  BranchTriple (code++[Instruction (JumpIf cc target)]) target take P Q.
Proof. intro T; eapply triple_branch; [exact T|apply flags_branch]. Qed.
Theorem label_triple name P : Triple [Label name] P P.
Proof.
  intros p h k d K C H N; specialize (N d H).
  pose proof (@labelSizeZero p h k name (segment_head C)) as Zero.
  cbn [List.length] in N; replace (k+1)%nat with (Datatypes.S k) in N by lia; rewrite Zero in N; exact N.
Qed.
Lemma end_label_address p (h : Host p) k prefix name : Segment p k (prefix++[Label name]) ->
  labels (hostExecutable h) name=addrOf h (k+List.length (prefix++[Label name])).
Proof.
  intro C; pose proof (@segment_app_right p k prefix [Label name] C) as L.
  rewrite (segment_label h L),List.length_app; cbn [List.length].
  apply (f_equal (addrOf h)); lia.
Qed.
Print Assumptions prefix_flags_branch.
End X64BranchHoare.
