(** Check the remaining negative search and discharge the bound. *)
From Stdlib Require Import NArith.
From Count Require Import Chain.
From Count Require Optimum Odd.

Example excludes : Odd.fast 23 1000001%N=false.
Proof. vm_compute. reflexivity. Qed.

Theorem eager n d : N.of_nat (S d)=1000001%N -> (fits n d <-> 24<=n).
Proof. exact (Optimum.threshold excludes n d). Qed.

Print Assumptions excludes.
Print Assumptions eager.
