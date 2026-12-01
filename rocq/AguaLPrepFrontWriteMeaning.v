(** Exact used-vector update and selected-index publication in the two
    disjoint preparation arrays allocated by the original program. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStackFrames AguaLArenaMemory AguaLArenaWriteRecordValue AguaLBceState AguaLPrepFront.
Import ListNotations X64Words AguaL AguaLStackFrames AguaLArenaMemory AguaLArenaWriteRecordValue AguaLBceState AguaLPrepFront.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepFrontWriteMeaning.
Definition PreparationWorkspace m out used total:=
 U out+U total<=U used/\U used+U total<wordModulus/\U used+U total<=Z.of_nat(List.length(words m(tier0 200))).
Theorem preparation_address base offset total:U base+U total<wordModulus->U offset<U total->U(add base offset)=U base+U offset.
Proof. intros Small Inside;rewrite add_unsigned;apply Z.mod_small;pose proof(U_range base);pose proof(U_range offset);lia. Qed.
Theorem preparation_addresses m out used total index query:
 PreparationWorkspace m out used total->U index<U total->U query<U total->add out index<>add used query.
Proof.
 intros[Separate[Small Room]]Index Query Same;apply(f_equal U)in Same.
 rewrite !(preparation_address _ _ total) in Same by(pose proof(U_range total);lia);pose proof(U_range query);lia.
Qed.
Theorem preparation_room m out used total index:
 PreparationWorkspace m out used total->U index<U total->
 bound(add out index)(words m(tier0 200))=true/\bound(add used index)(words m(tier0 200))=true.
Proof.
 intros[Separate[Small Room]]Index;pose proof(U_range total);split;unfold bound;apply Z.ltb_lt;rewrite(preparation_address _ _ total) by(pose proof(U_range total);lia);lia.
Qed.
Theorem prep_front_found_memory m out used index chosen:
 add chosen(W 1)<>W 0->
 prepFrontWrite m out used index(add chosen(W 1))=
 set64(set64 m(tier0 200)(add used chosen)(W 1))(tier0 200)(add out index)chosen.
Proof.
 intro Nonzero;unfold prepFrontWrite;rewrite(proj2(X64Words.eqb_false _ _)Nonzero).
 rewrite <-add_assoc,!add_sub_restore;reflexivity.
Qed.
Theorem preparation_workspace_write m out used total index found:
 PreparationWorkspace m out used total->PreparationWorkspace(prepFrontWrite m out used index found)out used total.
Proof.
 intros[Separate[Small Room]];split;[exact Separate|split;[exact Small|]].
 unfold prepFrontWrite;destruct(X64Words.eqb found(W 0));rewrite !size_set64;exact Room.
Qed.
Theorem prep_front_found_used m out used total index chosen query:
 PreparationWorkspace m out used total->U index<U total->U chosen<U total->U query<U total->add chosen(W 1)<>W 0->
 readWord(prepFrontWrite m out used index(add chosen(W 1)))(tier0 200)(add used query)=
 if X64Words.eqb query chosen then W 1 else readWord m(tier0 200)(add used query).
Proof.
 intros Geometry Index Chosen Query Nonzero;rewrite(prep_front_found_memory _ _ _ _ _ Nonzero).
 rewrite read_word_set64_index by exact(preparation_addresses _ _ _ _ _ _ Geometry Index Query).
 destruct(X64Words.eqb query chosen)eqn:Same.
 - apply X64Words.eqb_spec in Same;subst query;apply read_word_here;exact(proj2(preparation_room _ _ _ _ _ Geometry Chosen)).
 - apply read_word_set64_index;intro Equal;apply X64Words.eqb_false in Same;apply Same,U_injective.
   apply(f_equal U)in Equal;destruct Geometry as[Separate[Small Room]].
   rewrite !(preparation_address _ _ total) in Equal by assumption;lia.
Qed.
Local Opaque U W add sub set64 readWord.
Theorem prep_front_found_output m out used total index chosen:
 PreparationWorkspace m out used total->U index<U total->add chosen(W 1)<>W 0->
 readWord(prepFrontWrite m out used index(add chosen(W 1)))(tier0 200)(add out index)=chosen.
Proof.
 intros Geometry Index Nonzero;rewrite(prep_front_found_memory _ _ _ _ _ Nonzero);apply read_word_here.
 unfold bound;rewrite size_set64;exact(proj1(preparation_room _ _ _ _ _ Geometry Index)).
Qed.
Theorem prep_front_missing_used m out used total index query:
 PreparationWorkspace m out used total->U index<U total->U query<U total->
 readWord(prepFrontWrite m out used index(W 0))(tier0 200)(add used query)=readWord m(tier0 200)(add used query).
Proof.
 intros Geometry Index Query;unfold prepFrontWrite;rewrite X64Words.eqb_refl;apply read_word_set64_index.
 exact(preparation_addresses _ _ _ _ _ _ Geometry Index Query).
Qed.
Theorem prep_front_missing_output m out used total index:
 PreparationWorkspace m out used total->U index<U total->
 readWord(prepFrontWrite m out used index(W 0))(tier0 200)(add out index)=index.
Proof.
 intros Geometry Index;unfold prepFrontWrite;rewrite X64Words.eqb_refl;apply read_word_here;exact(proj1(preparation_room _ _ _ _ _ Geometry Index)).
Qed.
End AguaLPrepFrontWriteMeaning.
Print Assumptions AguaLPrepFrontWriteMeaning.prep_front_found_used.
Print Assumptions AguaLPrepFrontWriteMeaning.prep_front_found_output.
