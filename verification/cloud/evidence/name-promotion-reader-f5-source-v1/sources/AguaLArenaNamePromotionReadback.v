(** F5 source-only candidate: exact live name-record observations.
    No recursive call, final-state premise, fuel change, flag write or reset
    is performed. String byte validity and numeric fit remain explicit
    overlays in the typed companion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta AguaLArenaHandleDecodedRead
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNamePhysicalView AguaLArenaNamePoolBytes AguaLArenaLevelColumnCode
 AguaLArenaHandleTagTable AguaLArenaNameRecProjection.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaHandleBitOps AguaLArenaHandleNarrowEta AguaLArenaHandleDecodedRead
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaNameGraph AguaLArenaNamePhysical
 AguaLArenaNamePhysicalView AguaLArenaNamePoolBytes AguaLArenaLevelColumnCode
 AguaLArenaHandleTagTable AguaLArenaNameRecProjection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNamePromotionReadback.

Definition nameArmConstructor node := match node with
 |NodeAnon=>CAnon|NodeStr _ _=>CStr|NodeNum _ _=>CNum end.
Definition NameArmFields m t i node : Prop := match node with
 |NodeAnon=>True
 |NodeStr parent payload=>
   field(constructorSchema CStr)m t i(W 0)=parent /\
   namePoolBytes m(field(constructorSchema CStr)m t i(W 1))
    (field(constructorSchema CStr)m t i(W 2))=payload
 |NodeNum parent number=>
   field(constructorSchema CNum)m t i(W 0)=parent /\
   field(constructorSchema CNum)m t i(W 1)=number
 end.
Definition NameArmRecord m t i node : Prop :=
 U i<U(count(constructorSchema(nameArmConstructor node))m t) /\
 NameArmFields m t i node.

Local Opaque U W field count eqb readWord.
Theorem name_arm_node_read m t g i node : physicalNameNode m t g i=Some node ->
 g=nameNodeTag node /\ NameArmRecord m t i node.
Proof.
 unfold physicalNameNode.
 destruct(g=?0)eqn:Anon.
 - destruct(U i<?U(count(constructorSchema CAnon)m t))eqn:Inside;[|discriminate].
   intro View;injection View as Node;subst node;apply Z.eqb_eq in Anon.
   split;[exact Anon|split;[apply Z.ltb_lt;exact Inside|exact I]].
 - destruct(g=?1)eqn:Str.
   + destruct(U i<?U(count(constructorSchema CStr)m t))eqn:Inside;[|discriminate].
     intro View;injection View as Node;subst node;apply Z.eqb_eq in Str.
     split;[exact Str|split;[apply Z.ltb_lt;exact Inside|split;reflexivity]].
   + destruct(g=?2)eqn:Num;[|discriminate].
     destruct(U i<?U(count(constructorSchema CNum)m t))eqn:Inside;[|discriminate].
     intro View;injection View as Node;subst node;apply Z.eqb_eq in Num.
     split;[exact Num|split;[apply Z.ltb_lt;exact Inside|split;reflexivity]].
Qed.

(** These are the guards and readers of pn_arm. The nonzero flag is the
    actual saved word; it is not silently normalized to one. *)
Theorem name_arm_physical_read m raw node : physicalNameView m raw=Some node ->
 U raw<hmodulus /\ isWide(@decode NameKind raw)=false /\
 U(handleTierWord raw)<2 /\
 (handleTierWord raw<>W 0 -> readWord m(tier0 1)(W 1)<>W 0) /\
 handleTagWord arenaTagTable raw=W(nameNodeTag node) /\
 handleTierWord raw=W(tier(@decode NameKind raw)) /\
 handleIndexWord raw=W(index(@decode NameKind raw)) /\
 NameArmRecord m(handleTierWord raw)(handleIndexWord raw)node.
Proof.
 unfold physicalNameView.
 destruct(U raw<?hmodulus)eqn:Fit;[apply Z.ltb_lt in Fit|discriminate].
 destruct(isWide(@decode NameKind raw))eqn:Shape;cbn[negb andb];[discriminate|].
 destruct((tier(@decode NameKind raw)=?0)||
  negb(eqb(readWord m(tier0 1)(W 1))(W 0)))eqn:Open;[|discriminate].
 intro View;destruct(name_arm_node_read _ _ _ _ _ View)as[Tag Record].
 destruct(narrow_decoded_read NameKind raw Fit Shape)as[TagRead[TierRead IndexRead]].
 destruct(narrow_field_bounds NameKind(decode raw)Shape)as[G[T I]].
 assert(TierValue:U(W(tier(@decode NameKind raw)))=tier(@decode NameKind raw)).
 { apply word_constant_value;unfold wordModulus;lia. }
 assert(Opened:handleTierWord raw<>W 0 -> readWord m(tier0 1)(W 1)<>W 0).
 { intros Nonzero Closed;apply Bool.orb_true_iff in Open;destruct Open as[Zero|Flag].
   - apply Z.eqb_eq in Zero;apply Nonzero;rewrite TierRead,Zero;reflexivity.
   - rewrite Closed,X64Words.eqb_refl in Flag;discriminate. }
 split;[exact Fit|split;[congruence|split]].
 - rewrite TierRead,TierValue;lia.
 - split;[exact Opened|split;[rewrite TagRead,Tag;reflexivity|]].
   split;[exact TierRead|split;[exact IndexRead|]].
   rewrite TierRead,IndexRead;exact Record.
Qed.

Theorem name_arm_raw_roundtrip raw : U raw<hmodulus ->
 encode(@decode NameKind raw)=raw.
Proof. apply encode_decode. Qed.

End AguaLArenaNamePromotionReadback.
Print Assumptions AguaLArenaNamePromotionReadback.name_arm_node_read.
Print Assumptions AguaLArenaNamePromotionReadback.name_arm_physical_read.
Print Assumptions AguaLArenaNamePromotionReadback.name_arm_raw_roundtrip.
