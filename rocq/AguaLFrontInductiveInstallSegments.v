(** Empty and nonempty segments of the actual allocated block pointer table
    have exact nonwrapping addresses, including the empty final segment. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership.
Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallSegments.
Local Opaque U W add.
Theorem permanent_closed_subblock m base size offset width:
 PermanentOwned m base size->U offset+U width<=U size->
 U(add base offset)=U base+U offset/\PermanentOwned m(add base offset)width.
Proof.
 intros[Ready[Positive Span]]Fit.
 destruct Ready as[Small Header];unfold ParamSmall in Small.
 assert(Address:U(add base offset)=U base+U offset).
 { rewrite add_unsigned;apply Z.mod_small;pose proof(U_range offset);pose proof(U_range width);lia. }
 split;[exact Address|split;[split;assumption|unfold WorkBlock;rewrite Address;pose proof(U_range offset);split;lia]].
Qed.
Theorem permanent_range_end m base size:
 PermanentOwned m base size->U base+U size<wordModulus.
Proof. intros[[Small Header][Positive Span]];unfold ParamSmall in Small;lia. Qed.
End AguaLFrontInductiveInstallSegments.
Print Assumptions AguaLFrontInductiveInstallSegments.permanent_closed_subblock.
