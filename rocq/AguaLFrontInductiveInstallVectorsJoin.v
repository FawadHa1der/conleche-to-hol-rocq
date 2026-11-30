(** Join the three physical traversal results across the original contiguous
    block table, retaining earlier complete records through later writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveInstallSegments AguaLFrontInductiveInstallMap AguaLFrontInductiveInstallVectorFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveInstallSegments AguaLFrontInductiveInstallMap AguaLFrontInductiveInstallVectorFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallVectorsJoin.
Local Opaque U W add.
Theorem installed_vectors_join names levels lists graph persistent scratch typed ctored reced handles nameHandles levelHandles raw base lower types ctors recs:
 TenSourceState names levels lists graph persistent scratch typed handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch ctored handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch reced handles nameHandles levelHandles raw->
 Z.of_nat(List.length types+List.length ctors+List.length recs)<wordModulus->
 PermanentOwned typed base(W(Z.of_nat(List.length types+List.length ctors+List.length recs)))->
 U base+Z.of_nat(List.length types+List.length ctors+List.length recs)<=lower->
 PermanentExtension typed ctored(add base(W(Z.of_nat(List.length types))))(W(Z.of_nat(List.length ctors)))->
 PermanentExtension ctored reced(add base(W(Z.of_nat(List.length types+List.length ctors))))(W(Z.of_nat(List.length recs)))->
 PermanentInfoVector levels typed lower base types->
 PermanentInfoVector levels ctored lower(add base(W(Z.of_nat(List.length types))))ctors->
 PermanentInfoVector levels reced lower(add base(W(Z.of_nat(List.length types+List.length ctors))))recs->
 PermanentInfoVector levels reced lower base(types++ctors++recs).
Proof.
 intros Typed Ctored Reced TotalBound Whole Lower CtorFrame RecFrame Types Ctors Recs.
 assert(Total:U(W(Z.of_nat(List.length types+List.length ctors+List.length recs)))=Z.of_nat(List.length types+List.length ctors+List.length recs))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(TypeCount:U(W(Z.of_nat(List.length types)))=Z.of_nat(List.length types))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(CtorCount:U(W(Z.of_nat(List.length ctors)))=Z.of_nat(List.length ctors))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(RecCount:U(W(Z.of_nat(List.length recs)))=Z.of_nat(List.length recs))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(PrefixCount:U(W(Z.of_nat(List.length types+List.length ctors)))=Z.of_nat(List.length types+List.length ctors))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 destruct(permanent_closed_subblock typed base(W(Z.of_nat(List.length types+List.length ctors+List.length recs)))(W 0)(W(Z.of_nat(List.length types)))Whole ltac:(change(U(W 0))with 0;rewrite TypeCount,Total;lia))as[_ TypeOwned];rewrite add_zero in TypeOwned.
 destruct(permanent_closed_subblock typed base(W(Z.of_nat(List.length types+List.length ctors+List.length recs)))(W(Z.of_nat(List.length types)))(W(Z.of_nat(List.length ctors)))Whole ltac:(rewrite TypeCount,CtorCount,Total;lia))as[CtorAddress _].
 rewrite TypeCount in CtorAddress.
 assert(TypesAfter:PermanentInfoVector levels ctored lower base types).
 { eapply permanent_info_vector_before;[exact Typed|exact Ctored|exact TypeOwned|lia|exact CtorFrame|rewrite CtorAddress;lia|rewrite CtorAddress,CtorCount;lia|exact Types]. }
 assert(Prefix:PermanentInfoVector levels ctored lower base(types++ctors)).
 { apply permanent_info_vector_append;assumption. }
 assert(WholeAfter:PermanentOwned ctored base(W(Z.of_nat(List.length types+List.length ctors+List.length recs)))).
 { eapply permanent_owned_growth;[exact Whole|exact(proj1(permanent_extended_owned _ _ _ _ CtorFrame))|exact(permanent_extended_growth _ _ _ _ CtorFrame)]. }
 destruct(permanent_closed_subblock ctored base(W(Z.of_nat(List.length types+List.length ctors+List.length recs)))(W 0)(W(Z.of_nat(List.length types+List.length ctors)))WholeAfter ltac:(change(U(W 0))with 0;rewrite PrefixCount,Total;lia))as[_ PrefixOwned];rewrite add_zero in PrefixOwned.
 destruct(permanent_closed_subblock ctored base(W(Z.of_nat(List.length types+List.length ctors+List.length recs)))(W(Z.of_nat(List.length types+List.length ctors)))(W(Z.of_nat(List.length recs)))WholeAfter ltac:(rewrite PrefixCount,RecCount,Total;lia))as[RecAddress _].
 rewrite PrefixCount in RecAddress.
 assert(PrefixAfter:PermanentInfoVector levels reced lower base(types++ctors)).
 { eapply permanent_info_vector_before;[exact Ctored|exact Reced|rewrite length_app;exact PrefixOwned|rewrite length_app;lia|exact RecFrame|rewrite length_app,RecAddress;lia|rewrite RecAddress,RecCount;lia|exact Prefix]. }
 rewrite app_assoc;apply permanent_info_vector_append;[exact PrefixAfter|rewrite length_app;exact Recs].
Qed.
End AguaLFrontInductiveInstallVectorsJoin.
Print Assumptions AguaLFrontInductiveInstallVectorsJoin.installed_vectors_join.
