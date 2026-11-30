(** Earlier pointer segments and their complete reachable meanings survive
    installation into a following segment of the same allocated table. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallInfoLower AguaLFrontInductiveInstallMap AguaLFrontInductiveCtorCheckArithmetic.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentExtension
 AguaLFrontInductiveInstallInfo AguaLFrontInductiveInstallInfoLower AguaLFrontInductiveInstallMap AguaLFrontInductiveCtorCheckArithmetic.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallVectorFrame.
Local Opaque U W add.
Theorem permanent_info_vector_before names levels lists graph persistent scratch m final handles nameHandles levelHandles raw lower base infos destination size:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentOwned m base(W(Z.of_nat(List.length infos)))->Z.of_nat(List.length infos)<wordModulus->
 PermanentExtension m final destination size->U base+Z.of_nat(List.length infos)<=U destination->U destination+U size<=lower->
 PermanentInfoVector levels m lower base infos->PermanentInfoVector levels final lower base infos.
Proof.
 intros Before After Owned CountBound Extension BeforeDestination Lower Vector index info Found.
 assert(Inside:(index<List.length infos)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 assert(IndexWord:U(W(Z.of_nat index))=Z.of_nat index)by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 assert(CountWord:U(W(Z.of_nat(List.length infos)))=Z.of_nat(List.length infos))by(rewrite U_W,Z.mod_small;[reflexivity|lia]).
 destruct(work_block_address m 68 base(W(Z.of_nat(List.length infos)))(W(Z.of_nat index))(proj1 Owned)(proj2 Owned)ltac:(rewrite IndexWord,CountWord;lia))as[Address[Bound Room]].
 destruct(Vector index info Found)as[q[Read Meaning]];exists q;split.
 - rewrite(permanent_extended_prefix _ _ _ _ Extension _ Bound);[exact Read|left;rewrite Address,IndexWord;lia].
 - exact(permanent_info_extended_lower names levels lists graph persistent scratch m final handles nameHandles levelHandles raw destination size lower q info Before After Extension Lower Meaning).
Qed.
Theorem permanent_info_vector_append levels m lower base prefix suffix:
 PermanentInfoVector levels m lower base prefix->
 PermanentInfoVector levels m lower(add base(W(Z.of_nat(List.length prefix))))suffix->
 PermanentInfoVector levels m lower base(prefix++suffix).
Proof.
 intros Prefix Suffix index info Found;destruct(Nat.lt_ge_cases index(List.length prefix))as[First|Last].
 - rewrite nth_error_app1 in Found by exact First;exact(Prefix index info Found).
 - rewrite nth_error_app2 in Found by exact Last.
   destruct(Suffix(index-List.length prefix)%nat info Found)as[q[Read Meaning]];exists q;split;[|exact Meaning].
   rewrite add_assoc,natural_words_add in Read.
   replace(List.length prefix+(index-List.length prefix))%nat with index in Read by lia;exact Read.
Qed.
End AguaLFrontInductiveInstallVectorFrame.
Print Assumptions AguaLFrontInductiveInstallVectorFrame.permanent_info_vector_append.
