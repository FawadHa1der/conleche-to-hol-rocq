(** Physical unused marks denote the exact Boolean index set consumed by
    source pick; the selected write changes precisely its one original row. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLPrepFront AguaLPrepFrontWriteMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepFront AguaLPrepFrontWriteMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPrepareUsedMeaning.
Definition preparationUsed m used(index:nat):=negb(X64Words.eqb(readWord m(tier0 200)(add used(W(Z.of_nat index))))(W 0)).
Theorem preparation_index_unsigned total index:Z.of_nat index<U total->U(W(Z.of_nat index))=Z.of_nat index.
Proof. intro Bound;rewrite U_W;apply Z.mod_small;pose proof(U_range total);lia. Qed.
Theorem preparation_index_same total index chosen:
 Z.of_nat index<U total->U chosen<U total->
 X64Words.eqb(W(Z.of_nat index))chosen=Nat.eqb index(Z.to_nat(U chosen)).
Proof.
 intros Index Chosen;unfold X64Words.eqb;rewrite(preparation_index_unsigned total index Index).
 destruct(Nat.eqb index(Z.to_nat(U chosen)))eqn:Same.
 - apply Nat.eqb_eq in Same;subst index;rewrite Z2Nat.id by exact(proj1(U_range chosen));apply Z.eqb_refl.
 - apply Z.eqb_neq;intro Equal;apply Nat.eqb_neq in Same;apply Same;rewrite <-Equal,Nat2Z.id;reflexivity.
Qed.
Local Opaque U W add set64 readWord.
Theorem preparation_used_found m out used total index chosen query:
 PreparationWorkspace m out used total->U index<U total->U chosen<U total->Z.of_nat query<U total->add chosen(W 1)<>W 0->
 preparationUsed(prepFrontWrite m out used index(add chosen(W 1)))used query=
 Nat.eqb query(Z.to_nat(U chosen))||preparationUsed m used query.
Proof.
 intros Geometry Index Chosen Query Nonzero;unfold preparationUsed.
 rewrite(prep_front_found_used m out used total index chosen(W(Z.of_nat query))Geometry Index Chosen
   ltac:(rewrite(preparation_index_unsigned total query Query);exact Query)Nonzero).
 rewrite(preparation_index_same total query chosen Query Chosen);destruct(Nat.eqb query(Z.to_nat(U chosen)));reflexivity.
Qed.
Theorem preparation_used_missing m out used total index query:
 PreparationWorkspace m out used total->U index<U total->Z.of_nat query<U total->
 preparationUsed(prepFrontWrite m out used index(W 0))used query=preparationUsed m used query.
Proof.
 intros Geometry Index Query;unfold preparationUsed;rewrite(prep_front_missing_used m out used total index(W(Z.of_nat query))Geometry Index
   ltac:(rewrite(preparation_index_unsigned total query Query);exact Query));reflexivity.
Qed.
Local Transparent readWord.
Theorem preparation_used_workspace m final used:
 words final(tier0 200)=words m(tier0 200)->forall index,preparationUsed final used index=preparationUsed m used index.
Proof. intros Frame index;unfold preparationUsed,readWord;rewrite Frame;reflexivity. Qed.
End AguaLPrepareUsedMeaning.
Print Assumptions AguaLPrepareUsedMeaning.preparation_used_found.
