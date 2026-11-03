(** Concrete composition of short-circuit branches, including their local
    zero-width skip labels. No Boolean operation is a machine primitive. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import X64 X64Parse X64Layout X64Hoare X64BranchHoare.
Import ListNotations X64 X64Parse X64Layout X64Hoare X64BranchHoare.
Set Implicit Arguments.
Module X64ShortCircuit.
Theorem branch_append_label code target take name P Q : BranchTriple code target take P Q ->
  BranchTriple (code++[Label name]) target take P Q.
Proof.
  intros B p h k d K C H N; eapply B; [eapply segment_app_left; exact C|exact H|].
  intros t T; specialize (N t T); destruct take; [exact N|].
  pose proof (@segment_app_right p k code [Label name] C) as LabelHere.
  pose proof (@labelSizeZero p h (k+List.length code) name (segment_head LabelHere)) as Zero.
  rewrite List.length_app in N; cbn [List.length] in N.
  replace (k+(List.length code+1))%nat with (Datatypes.S (k+List.length code)) in N by lia.
  rewrite Zero in N; exact N.
Qed.
Theorem branch_chain a b target takeA takeB P Q R : BranchTriple a target takeA P Q ->
  (forall d,Q d -> if takeA then R d else BranchTriple b target takeB (fun t=>t=d) R) ->
  BranchTriple (a++b) target (orb takeA takeB) P R.
Proof.
  intros A B p h k d K C H N; eapply A; [eapply segment_app_left; exact C|exact H|].
  intros t T; specialize (B t T); destruct takeA; [apply N,B|].
  eapply B; [eapply segment_app_right; exact C|reflexivity|].
  intros u U; specialize (N u U); cbn [orb] in N.
  destruct takeB; [exact N|]; rewrite List.length_app in N.
  replace (k+List.length a+List.length b)%nat with (k+(List.length a+List.length b))%nat by lia; exact N.
Qed.
Theorem branch_skip a b skip target takeA takeB P Q R : BranchTriple a skip takeA P Q ->
  (forall d,Q d -> if takeA then R d else BranchTriple b target takeB (fun t=>t=d) R) ->
  BranchTriple (a++b++[Label skip]) target (andb (negb takeA) takeB) P R.
Proof.
  intros A B p h k d K C H N; eapply A; [eapply segment_app_left; exact C|exact H|].
  intros t T; specialize (B t T); destruct takeA.
  - specialize (N t B); cbn [negb andb] in N.
    rewrite (@end_label_address p h k (a++b) skip).
    + rewrite <-List.app_assoc; exact N.
    + rewrite <-List.app_assoc; exact C.
  - pose proof (@branch_append_label b target takeB skip (fun u=>u=t) R B) as Tail.
    eapply Tail; [eapply segment_app_right; exact C|reflexivity|].
    intros u U; specialize (N u U); cbn [negb andb] in N; destruct takeB; [exact N|].
    rewrite List.length_app in N.
    replace (k+List.length a+List.length (b++[Label skip]))%nat with
      (k+(List.length a+List.length (b++[Label skip])))%nat by lia; exact N.
Qed.
Print Assumptions branch_skip.
End X64ShortCircuit.
