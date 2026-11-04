(** Normal command contract with the actual source step and physical
    continuation state. Errors retain GPost, since earlier commands may have
    updated the heap before a later error; no rollback is assumed. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import X64 X64Hoare X64BranchHoare AguaL AguaLBce AguaLCompileContext AguaLCompileStmt AguaLCompilerState
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLFramedState AguaLStatementPost.
Import X64 X64Hoare X64BranchHoare AguaLBce AguaLCompileContext AguaLCompileStmt AguaLCompilerState
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLFramedState AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalNormal.
Definition PhysicalNormal G c path p fuel l d F budget s :=
  match AguaL.step p (AguaL.exec p fuel) s l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path s) (fun u=>u=d)
      (fun u=>FramedState G (withFacts c (postF (boundsFacts c) s)) l' u F budget /\ SPost G F d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ BranchTriple (compileS c path s) "ca_error"%string true (fun u=>u=d)
      (fun u=>GPost G (frameTop d F) d u)
  end.
Definition PhysicalLeaf G c path p fuel l d F budget s :=
  match AguaL.step p (AguaL.exec p fuel) s l with
  | AguaL.Ok (signal,l')=>signal=AguaL.Normal /\ Triple (compileS c path s) (fun u=>u=d)
      (fun u=>CompilerState (withFacts c (postF (boundsFacts c) s)) (layoutTable G) (layoutWorld G) l' u budget /\
        MemRel G (AguaL.heap l') (dmem u) /\ SPost G F d u)
  | AguaL.Error err=>err=AguaL.OutOfBounds /\ BranchTriple (compileS c path s) "ca_error"%string true (fun u=>u=d)
      (fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u)
  end.
Theorem physical_normal_of_leaf G c path p fuel l d F budget s : FramedState G c l d F budget ->
  PhysicalLeaf G c path p fuel l d F budget s -> PhysicalNormal G c path p fuel l d F budget s.
Proof.
  intros State Leaf; unfold PhysicalLeaf,PhysicalNormal in *; destruct (AguaL.step p (AguaL.exec p fuel) s l) as [[signal last]|err].
  - destruct Leaf as [Signal Correct]; split; [exact Signal|]. eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
    intros u [Compiler [Memory Post]]; split; [|exact Post]; eapply framed_after with (c:=c) (l:=l) (d:=d);
      [repeat split; reflexivity|exact State|exact Compiler|exact Memory|exact Post].
  - destruct Leaf as [Error Exit]; split; [exact Error|]. eapply branch_weaken with (Q:=fun u=>MemRel G (AguaL.heap l) (dmem u) /\ GPost G (frameTop d F) d u); [intros u Eq; exact Eq|intros u [_ Post]; exact Post|exact Exit].
Qed.
Print Assumptions physical_normal_of_leaf.
End AguaLPhysicalNormal.
