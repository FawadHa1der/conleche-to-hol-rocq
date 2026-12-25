From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead AppendPickCore AppendPickBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import AutoPriorTests.
From Joint Require AutoPrior SliceFast SlicePath.

(** Reverse physical order is neither necessary nor generally the
    canonical ordering. The two procedures can choose different
    topological orders on exactly the same dependency set. *)
Definition scrambled := [node [p;r] a 1 [0];node [p] a 0 [];node [q] a 0 []].
Definition both := request [r;q;z] a 2 [0;1].
Definition added := node [r;q;z] a 2 [0;1]::scrambled.

Example different :
  SliceFast.run 2 scrambled [both]=Some ([p;q;r],a,added) /\
  AutoPrior.auto 2 scrambled [both]=Some ([p;r;q],a,added).
Proof. vm_compute. repeat split. Qed.

Example hidden :
  SliceFast.run 2 [ident;cycle] [fresh]=Some ([q],a,[next;ident;cycle]) /\
  SliceFast.run 2 [cycle;ident] [fresh]=None /\
  SliceFast.run 2 [stub] [fresh]=None.
Proof. vm_compute. repeat split. Qed.

Example transitive :
  SliceFast.run 2 old [fresh]=Some ([p;q],a,extended) /\
  SliceFast.run 1 old [fresh]=None /\
  SliceFast.run 0 old []=Some ([],a,old) /\
  SlicePath.reachable old [fresh] p /\ ~SlicePath.reachable old [fresh] r.
Proof.
  assert (yes:SliceFast.run 2 old [fresh]=Some ([p;q],a,extended)) by (vm_compute;reflexivity).
  rewrite <-(@SlicePath.graph _ _ _ _ _ _ yes p),<-(@SlicePath.graph _ _ _ _ _ _ yes r).
  vm_compute. repeat split;intuition discriminate.
Qed.

Example unneeded_cycle :
  SliceFast.run 2 [cycle;node [p] a 0 []] [request [p;z] a 1 [0]]=
    Some ([p],a,[node [p;z] a 1 [0];cycle;node [p] a 0 []]).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions different.
Print Assumptions hidden.
Print Assumptions transitive.
Print Assumptions unneeded_cycle.
