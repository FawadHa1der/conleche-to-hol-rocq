(** The pinned basis presentations have finite universe-congruent
    syntax, including the separate equality index universe. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  SourceBasisStage SourceBasisStored StoredLevelSyntax StoredLfpDatum StoredEqFamily StoredNatFamily StoredZeroFamily StoredUnaryFamily.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisLevelSyntax.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Theorem holds:forall kind datum,In datum(SourceBasisStored.blocks C M H kind)->StoredLevelSyntax.Holds datum.
Proof.
  intros kind datum inside;destruct kind;cbn[SourceBasisStored.blocks]in inside;try contradiction;
    destruct inside as[<-|[]];intros phi psi equal;constructor;try reflexivity.
  intro c;apply Level_eval_phi_congr;exact equal.
Qed.
End Basis.
End SourceBasisLevelSyntax.
Print Assumptions SourceBasisLevelSyntax.holds.
