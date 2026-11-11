(** Full source admission projects to the previously established
    satisfying/off-hole witness. Owner and G obligations are retained in
    the source predicate; fitted parameters and all-component index
    agreement can therefore be reused without replacing full admission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity
  StoredLfpDatum NestedPosDeriv SourcePosTree SourceNodeOwners SourceNodeCoordinates SourceNodeAdmissible SourceNodeAdmission.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeAdmissionProjection.
Import BlockPositivity NestedPositivity.
Section Projection.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Theorem witness:forall par b G rho,0<b->
  SourceNodeAdmissible.Adm C M H(em_cval model)env ctx own blocks ns phi base xs root par b G rho->
  SourceNodeAdmission.Witness C M H env model phi ctx root base xs(SourceNodeOwners.entry ns b)rho.
Proof.
  intros par[|i]G rho positive accepted;[lia|].
  destruct accepted as[sigma[valuation equal]];destruct valuation as[sat agree members frames].
  rewrite SourceNodeCoordinates.entry_successor;exists sigma;exact(conj sat(conj agree equal)).
Qed.
End Projection.
End SourceNodeAdmissionProjection.
Print Assumptions SourceNodeAdmissionProjection.witness.
