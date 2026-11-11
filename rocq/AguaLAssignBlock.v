(** Read-only assignment blocks preserve locals outside their exact outputs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLBceLoads.
Import ListNotations X64Words AguaL AguaLBceLoads.
Unset Implicit Arguments.
Module AguaLAssignBlock.
Fixpoint assignOutputs c : option (list nat) := match c with
| Skip=>Some [] | Assign x _=>Some [x]
| Seq c d=>match assignOutputs c,assignOutputs d with Some xs,Some ys=>Some (xs++ys)|_,_=>None end
| _=>None end.
Theorem assign_block_frame p k c xs s r t : assignOutputs c=Some xs ->
  step p k c s=Ok (r,t) -> r=Normal /\ heap t=heap s /\ forall x,~In x xs -> locals t x=locals s x.
Proof.
  revert xs s r t; induction c as [|v e|a i e|a i e|c1 IHc1 c2 IHc2|b c1 IHc1 c2 IHc2|b c IHc| |es|outputs name args|e|g e|a u i e|dest di source si n|dest di source si n|v source i e classes|a u i e]; intros xs s r t Outputs Run; cbn [assignOutputs] in Outputs; try discriminate.
  - injection Outputs as <-; inversion Run; subst; repeat split; reflexivity.
  - injection Outputs as <-; cbn [step] in Run; destruct (bind_ok Run) as [value [Eval Result]].
    inversion Result; subst; split; [reflexivity|split; [reflexivity|]].
    intros x Not; assert (N:x<>v) by (intro E; apply Not; left; symmetry; exact E).
    cbn [setLoc locals]; rewrite (proj2 (Nat.eqb_neq x v) N); reflexivity.
  - destruct (assignOutputs c1) as [first|] eqn:First; [|discriminate].
    destruct (assignOutputs c2) as [second|] eqn:Second; [|discriminate].
    injection Outputs as <-; cbn [step] in Run.
    destruct (bind_ok Run) as [[sig mid] [Run1 Rest]].
    destruct (IHc1 first s sig mid eq_refl Run1) as [Signal [Heap1 Loc1]]; subst sig.
    destruct (IHc2 second mid r t eq_refl Rest) as [Signal [Heap2 Loc2]].
    split; [exact Signal|split; [rewrite Heap2; exact Heap1|]].
    intros x Not; rewrite Loc2,Loc1; [reflexivity|intro I; apply Not,in_or_app; left; exact I|intro I; apply Not,in_or_app; right; exact I].
Qed.
Print Assumptions assign_block_frame.
End AguaLAssignBlock.
