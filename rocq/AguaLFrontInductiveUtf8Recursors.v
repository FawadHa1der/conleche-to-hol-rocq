(** Every recursor-validation observation survives decoding string literals. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax ScanTypes ExportC AguaLFrontInductiveUtf8Shape AguaLFrontInductiveUtf8Lookup.
Import ListNotations ScanTypes AguaLFrontInductiveUtf8Shape AguaLFrontInductiveUtf8Lookup.
Unset Implicit Arguments.
Module AguaLFrontInductiveUtf8Recursors.
Theorem expected_k_shapes raw rich:Forall2 ExprShape raw rich->forall listed ctors,
 ExportC.kExpected raw listed ctors=ExportC.kExpected rich listed ctors.
Proof.
 intro Related;destruct Related as[|a b raw rich Shape Rest];intros listed ctors;[reflexivity|].
 destruct Rest as[|a' b' raw rich Next Rest];[|reflexivity].
 destruct listed as[|names[|names' listed]];try reflexivity.
 destruct names as[|name[|name' names]];try reflexivity.
 destruct ctors as[|ctor[|ctor' ctors]];try reflexivity.
 destruct Shape as[Length[Sort Result]];unfold indResultSort in Result;unfold ExportC.kExpected.
 destruct(ExportC.piResult a), (ExportC.piResult b);try discriminate;try reflexivity.
 injection Result as Same;now subst.
Qed.
Theorem index_shapes raw rich:Forall2 ExprShape raw rich->forall rn owner params indices names,
 ExportC.validateIndices rn owner params indices names raw=
 ExportC.validateIndices rn owner params indices names rich.
Proof.
 intro Related;induction Related as[|a b raw rich Shape Rest IH];intros rn owner params indices[|name names];
 cbn[ExportC.validateIndices];try reflexivity.
 destruct Shape as[Length[Sort Result]];rewrite Sort;rewrite IH;reflexivity.
Qed.
Theorem recursor_shapes left right:
 (forall i,ExportC.name left i=ExportC.name right i)->forall raw rich,
 Forall2 ExprShape raw rich->forall params nTypes nCtors expected names record,
 ExportC.validateRec left params nTypes nCtors expected names raw record=
 ExportC.validateRec right params nTypes nCtors expected names rich record.
Proof.
 intros Names raw rich Related params nTypes nCtors expected names record.
 unfold ExportC.validateRec;rewrite Names.
 destruct(ExportC.name right(cvName(recCV record)))as[err|rn];cbn[ExportC.bind];[reflexivity|].
 destruct(negb(Nat.eqb(recNumParams record)params));[reflexivity|].
 destruct(negb(Nat.eqb(recNumMotives record)nTypes));[reflexivity|].
 destruct(negb(Nat.eqb(recNumMinors record)nCtors));[reflexivity|].
 assert(Indices:forall owner,ExportC.validateIndices rn owner params(recNumIndices record)names raw=
   ExportC.validateIndices rn owner params(recNumIndices record)names rich).
 { intro owner;apply index_shapes;exact Related. }
 destruct rn;cbn[ExportC.bind];try reflexivity.
 rewrite Indices;reflexivity.
Qed.
End AguaLFrontInductiveUtf8Recursors.
Print Assumptions AguaLFrontInductiveUtf8Recursors.recursor_shapes.
