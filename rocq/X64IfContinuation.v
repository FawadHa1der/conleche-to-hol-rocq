(** The actual if/else labels and unconditional jump transport an arbitrary
    body continuation. External exits remain untouched, so nested control
    is covered without restricting a body to one predetermined exit. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import X64 X64Parse X64Layout X64Hoare X64BranchHoare X64IfHoare.
Import ListNotations X64 X64Parse X64Layout X64Hoare X64BranchHoare X64IfHoare.
Set Implicit Arguments.
Module X64IfContinuation.
Theorem if_continuation condition yes no alternative finish choose P Q prog (h:Host prog) k d K :
  Segment prog k (ifCode condition yes no alternative finish) ->
  BranchTriple condition alternative (negb choose) P Q -> P d ->
  (forall kb,Segment prog kb (if choose then yes else no) ->
    (forall out,Eventually (hostExecutable h) K (State out (addrOf h (k+List.length (ifCode condition yes no alternative finish)))) ->
      Eventually (hostExecutable h) K (State out (addrOf h (kb+List.length (if choose then yes else no))))) ->
    forall mid,Q mid -> Eventually (hostExecutable h) K (State mid (addrOf h kb))) ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros Code Cond Pre Body; unfold ifCode in Code.
  pose proof (@segment_app_right prog k condition _ Code) as AfterCond.
  pose proof (@segment_app_right prog (k+List.length condition) yes _ AfterCond) as Middle.
  cbn [List.app] in Middle; eapply Cond; [eapply segment_app_left; exact Code|exact Pre|].
  intros mid Qm; destruct choose; cbn [negb] in *.
  - eapply Body; [eapply segment_app_left; exact AfterCond| |exact Qm].
    intros out Next; eapply ev_instruction; [eapply segment_instruction; exact Middle|].
    cbn [interp All]; rewrite (@end_label_address prog h k (condition++yes++[Instruction (Jump finish);Label alternative]++no) finish).
    + unfold ifCode in Next; rewrite <-!app_assoc; exact Next.
    + rewrite <-!app_assoc; exact Code.
  - rewrite (segment_label h (segment_tail Middle)); eapply Body.
    + eapply segment_app_left; exact (segment_tail (segment_tail Middle)).
    + intros out Next.
      pose proof (@segment_app_right prog (Datatypes.S (Datatypes.S (k+List.length condition+List.length yes))) no [Label finish]
        (segment_tail (segment_tail Middle))) as End.
      rewrite <-(@labelSizeZero prog h _ finish (segment_head End)).
      unfold ifCode in Next; rewrite !List.length_app in Next; cbn [List.length] in Next.
      replace (Datatypes.S (Datatypes.S (Datatypes.S (k+List.length condition+List.length yes))+List.length no))%nat with
        (k+(List.length condition+(List.length yes+(2+(List.length no+1)))))%nat by lia; exact Next.
    + exact Qm.
Qed.
Print Assumptions if_continuation.
End X64IfContinuation.
