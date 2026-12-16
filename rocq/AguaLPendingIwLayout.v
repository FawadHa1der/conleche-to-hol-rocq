(** The four equalities of the workspace criterion refer to calls
    inside check_block. They hold at a reached inductive site before
    considering the result of check_block. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaCheckerSourceProgram
  AguaLPendingIndBranch AguaLPendingBlockSites AguaLPendingBlockFinal
  AguaLPendingBlockAgreement AguaLPendingIwFormer AguaLPendingIwCtors
  AguaLPendingIwRecAgreement.
Import ListNotations X64Words AguaL AguaLPendingIndBranch AguaLPendingBlockSites
  AguaLPendingBlockFinal.
Unset Implicit Arguments.
Module AguaLPendingIwLayout.

Theorem reached fuel v src n p before shape m :
  Reached fuel src n p before shape m -> Layout fuel v src n shape m.
Proof.
  intro Path. apply AguaLPendingBlockAgreement.layout.
  intros forms ctors nf nc nr nrT majorT majorR SitesAt.
  split.
  - exact (AguaLPendingIwFormer.reached_forms
      fuel v src n p before shape m forms ctors nf nc nr nrT majorT majorR Path SitesAt).
  - split.
    + exact (AguaLPendingIwCtors.reached_ctors
        fuel v src n p before shape m forms ctors nf nc nr nrT majorT majorR Path SitesAt).
    + exact (AguaLPendingIwRecAgreement.reached_recursors
        fuel v src n p before shape m forms ctors nf nc nr nrT majorT majorR Path SitesAt).
Qed.

Theorem workspace base i infos params v : Workspace base i infos params v.
Proof.
  intros k before blocks packed p shape site _ _ _ _ _ _ Path.
  exact (reached k v _ _ p packed shape site Path).
Qed.

End AguaLPendingIwLayout.
Print Assumptions AguaLPendingIwLayout.reached AguaLPendingIwLayout.workspace.
