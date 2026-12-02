(** The outer ground-name test uses the exact source later-position guard;
    it deliberately has no popped-record self-edge exclusion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning
 AguaLHoistIndexGet AguaLHoistSourceIndex AguaLHoistIndexWords.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLHoistIndexGet AguaLHoistSourceIndex AguaLHoistIndexWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistGroundDecision.
Definition groundGuard index found:=negb(eqb found(W 0))&&(U(add index(W 1))<?U found).
Local Opaque U W add readWord.
Theorem source_guard m table lookup key name index sourceIndex size:
 IndexMeaning m table lookup->FrontNameMeaning m key name->SourceHoistIndex.Bounded size lookup->
 U index=Z.of_nat sourceIndex->(sourceIndex<size)%nat->Z.of_nat size<wordModulus->
 groundGuard index(indexResult table key)=match SourceHoistIndex.get lookup name with
 |None=>false|Some position=>Nat.ltb sourceIndex position end.
Proof.
 intros Meaning Name Bounded Index Inside Size;rewrite(lookup_meaning m table lookup key name Meaning Name).
 unfold groundGuard;destruct(SourceHoistIndex.get lookup name)as[position|]eqn:Found.
 - rewrite(encoded_nonzero size position(Bounded name position Found)Size),(position_word index sourceIndex Index).
   rewrite(encoded_less size sourceIndex position Inside(Bounded name position Found)Size);reflexivity.
 - rewrite X64Words.eqb_refl;reflexivity.
Qed.
End AguaLHoistGroundDecision.
Print Assumptions AguaLHoistGroundDecision.source_guard.
