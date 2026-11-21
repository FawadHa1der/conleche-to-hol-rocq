(** Typed constructor-name ID vectors retain exact source naturals in their
    physically allocated array-71 segment, beyond the append-time header. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInductiveWorkCode
 AguaLFrontInductiveWorkBlock AguaLFrontInductiveWorkSegment.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInductiveWorkCode
 AguaLFrontInductiveWorkBlock AguaLFrontInductiveWorkSegment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveIdVector.
Definition IdVector m base(ids:list nat):Prop:=
 Z.of_nat(List.length ids)<wordModulus/\WorkReady m 71/\WorkBlock m 71 base(W(Z.of_nat(List.length ids)))/\
 Forall(fun n=>Z.of_nat n<wordModulus)ids/\
 forall index value,nth_error ids index=Some value->
 readWord m(tier0 71)(add base(W(Z.of_nat index)))=W(Z.of_nat value).
Local Opaque U W add.
Theorem id_vector_segment m base ids:
 WorkReady m 71->WorkSegment m 71 base(map(fun n=>W(Z.of_nat n))ids)->
 Forall(fun n=>Z.of_nat n<wordModulus)ids->IdVector m base ids.
Proof.
 intros Ready[Positive[Header Values]]Ranges;rewrite map_length in Header.
 assert(Length:0<=Z.of_nat(List.length ids)<wordModulus)by(pose proof(U_range(readWord m(tier0 71)(W 0)));lia).
 split;[lia|split;[exact Ready|split;[split;[exact Positive|rewrite U_W,Z.mod_small by exact Length;lia]|split;[exact Ranges|]]]].
 intros index value Found;apply Values;rewrite nth_error_map,Found;reflexivity.
Qed.
Theorem id_vector_retained m final base ids:
 IdVector m base ids->WorkReady final 71->
 U(readWord m(tier0 71)(W 0))<=U(readWord final(tier0 71)(W 0))->
 WorkPrefix m final 71(readWord m(tier0 71)(W 0))->IdVector final base ids.
Proof.
 intros[Length[Ready[Block[Ranges Values]]]]FinalReady Growth Prefix.
 split;[exact Length|split;[exact FinalReady|split;[eapply work_block_header_growth;[exact Block|exact Growth]|split;[exact Ranges|]]]].
 intros index value Found;rewrite Prefix;[apply Values;exact Found|].
 assert(Index:(index<List.length ids)%nat)by(apply nth_error_Some;rewrite Found;discriminate).
 assert(Offset:U(W(Z.of_nat index))<U(W(Z.of_nat(List.length ids)))).
 { rewrite !U_W,!Z.mod_small by lia;lia. }
 exact(proj1(proj2(work_block_address m 71 base(W(Z.of_nat(List.length ids)))(W(Z.of_nat index))Ready Block Offset))).
Qed.
Theorem id_vector_frame allowed m final base ids:
 WordStoreFrame allowed m final->~In 71%nat allowed->IdVector m base ids->IdVector final base ids.
Proof.
 intros Frame Other Stored;unfold IdVector,WorkReady,WorkSmall,WorkBlock,readWord in *.
 rewrite(word_store_arrays _ _ _ Frame(tier0 71)Other);exact Stored.
Qed.
End AguaLFrontInductiveIdVector.
Print Assumptions AguaLFrontInductiveIdVector.id_vector_retained.
