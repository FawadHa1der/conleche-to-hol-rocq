(** Later front selections retain every earlier published output index.
    The disjoint used range cannot alias any output cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepFind AguaLPrepFindFirst AguaLPrepFront AguaLPrepFrontWriteMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepFind AguaLPrepFindFirst AguaLPrepFront AguaLPrepFrontWriteMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepFrontOutputFrame.
Local Opaque U W add sub set64 readWord prepFindResult.
Theorem preparation_output_distinct m out used total query index:
 PreparationWorkspace m out used total->U query<U index->U index<U total->add out index<>add out query.
Proof.
 intros[Separate[Small Room]]Before Inside Same;apply(f_equal U)in Same.
 rewrite !(preparation_address _ _ total)in Same by(pose proof(U_range total);lia);lia.
Qed.
Theorem prep_front_found_before m out used total index chosen query:
 PreparationWorkspace m out used total->U query<U index->U index<U total->U chosen<U total->add chosen(W 1)<>W 0->
 readWord(prepFrontWrite m out used index(add chosen(W 1)))(tier0 200)(add out query)=readWord m(tier0 200)(add out query).
Proof.
 intros Geometry Before Inside Chosen Nonzero;rewrite(prep_front_found_memory _ _ _ _ _ Nonzero).
 rewrite read_word_set64_index by exact(preparation_output_distinct _ _ _ _ _ _ Geometry Before Inside).
 apply read_word_set64_index;intro Same;apply(preparation_addresses m out used total query chosen Geometry ltac:(lia)Chosen);symmetry;exact Same.
Qed.
Theorem prep_front_missing_before m out used total index query:
 PreparationWorkspace m out used total->U query<U index->U index<U total->
 readWord(prepFrontWrite m out used index(W 0))(tier0 200)(add out query)=readWord m(tier0 200)(add out query).
Proof.
 intros Geometry Before Inside;unfold prepFrontWrite;rewrite X64Words.eqb_refl;apply read_word_set64_index.
 exact(preparation_output_distinct _ _ _ _ _ _ Geometry Before Inside).
Qed.
Theorem prep_front_search_before m out used total pre index key query:
 PreparationWorkspace m out used total->U pre<=U total->U query<U index->U index<U pre->
 readWord(prepFrontWrite m out used index(prepFindResult(Z.to_nat(U total-U pre))m used key pre))(tier0 200)(add out query)=
 readWord m(tier0 200)(add out query).
Proof.
 intros Geometry Prefix Before Inside.
 assert(Count:U pre+Z.of_nat(Z.to_nat(U total-U pre))=U total)by(rewrite Z2Nat.id by lia;lia).
 assert(Small:U pre+Z.of_nat(Z.to_nat(U total-U pre))<wordModulus)by(rewrite Count;exact(proj2(U_range total))).
 destruct(prep_find_first(Z.to_nat(U total-U pre))m used key pre Small)as[[Missing None]|[chosen[Found[Range Rest]]]].
 - rewrite Missing;exact(prep_front_missing_before m out used total index query Geometry Before ltac:(lia)).
 - rewrite Found;apply(prep_front_found_before m out used total index chosen query Geometry Before ltac:(lia));[rewrite Count in Range;lia|].
   exact(prep_found_nonzero(Z.to_nat(U total-U pre))pre chosen Small Range).
Qed.
End AguaLPrepFrontOutputFrame.
Print Assumptions AguaLPrepFrontOutputFrame.prep_front_search_before.
