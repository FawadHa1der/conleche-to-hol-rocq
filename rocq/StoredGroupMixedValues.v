(** Mixing arbitrary candidates into the current carrier changes no
    reached-group source hole: every such hole selects a member of the
    recorded group. Auxiliary coordinates stay in the carrier. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity AccessGroups HoleMono
  StoredLfpDatum StoredContainerGroup StoredGroupCoordinates StoredGroupValues.
Unset Implicit Arguments.
Module StoredGroupMixedValues.
Section Values.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(ctx:BlockPositivity.NestCtx)(datum:StoredLfpDatum.Data V)(hi:nat)(us:list Level)(ds:list Expr)(grp:list(Name*Expr)).
Hypothesis names:length(StoredLfpDatum.names datum)=StoredLfpDatum.members datum.
Hypothesis group:StoredContainerGroup.Facts ctx datum hi us ds grp.
Theorem values:forall psi rho X,
  StoredGroupValues.values C M H datum psi grp rho
    (GroupAccessibility.mixT M(fun m=>m<StoredLfpDatum.members datum)(StoredLfpDatum.carrier C M H datum psi rho)X)=
  StoredGroupValues.values C M H datum psi grp rho X.
Proof.
  intros psi rho X;unfold StoredGroupValues.values;apply map_ext_in;intros m inside.
  pose proof(proj1(Forall_forall _ _)(StoredGroupCoordinates.bounded V ctx datum hi us ds grp names group)m inside)as member.
  unfold StoredLfpDatum.holeValue,GroupAccessibility.mixT.
  destruct(P.decide M(m<StoredLfpDatum.members datum));[reflexivity|contradiction].
Qed.
Theorem frame:forall psi rho base X,
  HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp rho
    (GroupAccessibility.mixT M(fun m=>m<StoredLfpDatum.members datum)(StoredLfpDatum.carrier C M H datum psi rho)X))base=
  HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp rho X)base.
Proof. intros;rewrite values;reflexivity. Qed.
End Values.
End StoredGroupMixedValues.
Print Assumptions StoredGroupMixedValues.values.
