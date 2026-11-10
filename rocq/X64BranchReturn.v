(** A real taken branch to a return block in the same program. The target
    address comes from the Host label map and its proved source interval. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Parse X64Layout X64Hoare X64BranchHoare X64ReturnHoare.
Import ListNotations X64 X64Parse X64Layout X64Hoare X64BranchHoare X64ReturnHoare.
Set Implicit Arguments.
Module X64BranchReturn.
Theorem branch_return code gap label tail target P Q R :
  BranchTriple code label true P Q -> ReturnTriple (Label label::tail) target Q R ->
  ReturnTriple (code++gap++Label label::tail) target P R.
Proof.
  intros Branch Return p h k d K Code Initial Next.
  pose proof (@segment_app_right p (k+List.length code) gap (Label label::tail)
    (@segment_app_right p k code (gap++Label label::tail) Code)) as Tail.
  pose proof (@segment_head p (k+List.length code+List.length gap) (Label label) tail Tail) as At.
  eapply Branch; [eapply segment_app_left; exact Code|exact Initial|].
  intros ready Ready; rewrite (@labelAt p h _ label At).
  eapply Return; [exact Tail|exact Ready|exact Next].
Qed.
Print Assumptions branch_return.
End X64BranchReturn.
