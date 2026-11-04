(** Compose the actual ordinary sequence lowering with complete physical
    success/error posts. A later failure permits earlier heap effects. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import X64Hoare X64BranchHoare X64JumpHoare AguaL AguaLBce AguaLGenContract AguaLCompileCond
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLNormalStatement AguaLMemoryContext
  AguaLFramedState AguaLStatementPost AguaLPhysicalNormal.
Import X64Hoare X64BranchHoare X64JumpHoare AguaLBce AguaLGenContract AguaLCompileCond
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLNormalStatement AguaLMemoryContext
  AguaLFramedState AguaLStatementPost AguaLPhysicalNormal.
Set Implicit Arguments.
Module AguaLPhysicalSequence.
Theorem physical_sequence G c path p fuel l d F budget a b : tailCode c a b=None -> NormalSignal p fuel b ->
  PhysicalNormal G c (child path 1) p fuel l d F budget a ->
  (forall l' u,AguaL.step p (AguaL.exec p fuel) a l=AguaL.Ok (AguaL.Normal,l') -> FramedState G (withFacts c (postF (boundsFacts c) a)) l' u F budget ->
    PhysicalNormal G (withFacts c (postF (boundsFacts c) a)) (child path 2) p fuel l' u F budget b) ->
  PhysicalNormal G c path p fuel l d F budget (AguaL.Seq a b).
Proof.
  intros Tail Signals Left Right; unfold PhysicalNormal in *; cbn [AguaL.step].
  destruct (AguaL.step p (AguaL.exec p fuel) a l) as [[signal mid]|err] eqn:A.
  - destruct Left as [Signal Left]; subst signal; cbn [AguaL.bind].
    destruct (AguaL.step p (AguaL.exec p fuel) b mid) as [[signal last]|err] eqn:B.
    + split; [pose proof (Signals mid) as Signal; rewrite B in Signal; exact Signal|]; cbn [compileS]; rewrite Tail.
      eapply triple_bind; [exact Left|]; intros u [State Post].
      specialize (Right mid u eq_refl State); rewrite B in Right; destruct Right as [_ Correct].
      eapply triple_weaken; [intros v Eq; exact Eq| |exact Correct].
      intros v [State' Post']; split; [rewrite postF_sequence; exact State'|eapply spost_trans; [exact Post|exact Post']].
    + split; [pose proof (Signals mid) as Error; rewrite B in Error; exact Error|].
      cbn [compileS]; rewrite Tail; eapply triple_branch_bind; [exact Left|].
      intros u [State Post]; specialize (Right mid u eq_refl State); rewrite B in Right.
      eapply branch_weaken; [intros v Eq; exact Eq| |exact (proj2 Right)].
      intros v Post'; eapply spost_trans_g; [exact Post|exact Post'].
  - destruct Left as [Err Exit]; cbn [AguaL.bind]; split; [exact Err|cbn [compileS]; rewrite Tail; apply branch_taken_suffix,Exit].
Qed.
Print Assumptions physical_sequence.
End AguaLPhysicalSequence.
