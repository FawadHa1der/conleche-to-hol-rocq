(** For a successful phase A, direct basis rows are impossible.
    The only remaining immediate width obligation is inductive. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLPreparedSourceRows
  AguaLPendingReady AguaLPendingDriver AguaLPendingChoice AguaLPendingSourceRank
  AguaLPendingRankFold AguaLPendingMachineStep AguaLPendingAxiomName
  AguaLPendingAxiomWidth AguaLPendingBasisCount AguaLPendingQuotWidth
  AguaLPendingInstallROM.
Import X64Words AguaLPreparedSourceRows AguaLPendingChoice AguaLPendingSourceRank
  AguaLPendingMachineStep.
Unset Implicit Arguments.
Module AguaLPendingWidths.

Definition Inductives base ds :=
  forall i block np v, nth_error ds i = Some (DeclInd block np) ->
    ContextAt base i (DeclInd block np) -> U v = Z.of_nat (rank ds i) ->
    Exceptional base i (DeclInd block np) v.

Theorem widths base ds :
  AguaLPendingBasisCount.ROM base ->
  Inductives base ds -> AguaLPendingRankFold.Widths base ds.
Proof.
  intros ROM Blocks i d v Here Context Before.
  destruct d as [cv|cv body hint|cv body|cv body|kind|block np|q cv].
  - exact (AguaLPendingAxiomWidth.axiom _ _ _ _ Context).
  - exact I.
  - exact I.
  - exact I.
  - exact (False_rect _ (AguaLPendingAxiomName.no_basis _ _ _ Context)).
  - exact (Blocks _ _ _ _ Here Context Before).
  - exact (AguaLPendingQuotWidth.exceptional _ _ _ _ _ Context ROM).
Qed.

Theorem prepared input pins user levels base m count :
  AguaLPendingDriver.Handoff input pins m count ->
  AguaLPendingReady.Prepared input user levels base m count ->
  Inductives base (preparedDecls user) ->
  AguaLPendingRankFold.Widths base (preparedDecls user).
Proof.
  intros Hand Ready.
  exact (widths _ _ (AguaLPendingInstallROM.prepared _ _ _ _ _ _ _ Hand Ready)).
Qed.
End AguaLPendingWidths.
Print Assumptions AguaLPendingWidths.widths AguaLPendingWidths.prepared.
