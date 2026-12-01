(** The original note guard is exactly the source later-dependency test
    together with the unmarked physical target condition. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning
 AguaLHoistTargetArray AguaLHoistIndexGet AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistNote.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning
 AguaLHoistTargetArray AguaLHoistIndexGet AguaLHoistSourceIndex AguaLHoistIndexWords AguaLHoistNote.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistNoteDecision.
Definition eligible index current(target:list(option nat))(found:option nat):bool:=match found with
 |None=>false|Some position=>Nat.ltb index position&&negb(Nat.eqb position current)&&
 match nth position target None with None=>true|Some _=>false end end.
Local Opaque U W add sub readWord.
Theorem target_zero m base target position slot:
 TargetArray m base target->nth_error target position=Some slot->
 X64Words.eqb(readWord m(tier0 200)(add base(W(Z.of_nat position))))(W 0)=
 match slot with None=>true|Some _=>false end.
Proof.
 intros Cells Found;unfold X64Words.eqb;rewrite(Cells position slot Found);change((targetCode slot=?0)=match slot with None=>true|Some _=>false end).
 destruct slot;cbn[targetCode];[apply Z.eqb_neq;rewrite Nat2Z.inj_succ;lia|reflexivity].
Qed.
Theorem source_guard m table sourceIndex key name index current base sourcePosition sourceCurrent target size:
 IndexMeaning m table sourceIndex->FrontNameMeaning m key name->SourceHoistIndex.Bounded size sourceIndex->
 U index=Z.of_nat sourcePosition->U current=Z.of_nat sourceCurrent->
 (sourcePosition<size)%nat->(sourceCurrent<size)%nat->Z.of_nat size<wordModulus->
 List.length target=size->TargetArray m base target->
 noteGuard m index current base(indexResult table key)=eligible sourcePosition sourceCurrent target(SourceHoistIndex.get sourceIndex name).
Proof.
 intros Meaning Name Bounded Position Current PositionInside CurrentInside Size Length Cells.
 rewrite(lookup_meaning m table sourceIndex key name Meaning Name);unfold noteGuard,eligible.
 destruct(SourceHoistIndex.get sourceIndex name)as[found|]eqn:Found;[|rewrite X64Words.eqb_refl;reflexivity].
 pose proof(Bounded name found Found)as Inside.
 rewrite(encoded_nonzero size found Inside Size),(position_word index sourcePosition Position),(position_word current sourceCurrent Current).
 rewrite(encoded_less size sourcePosition found PositionInside Inside Size),(encoded_equal size found sourceCurrent Inside CurrentInside Size),encoded_address.
 destruct(nth_error target found)as[slot|]eqn:Slot.
 - rewrite(target_zero m base target found slot Cells Slot),(nth_error_nth target found None Slot);destruct slot;destruct(Nat.ltb sourcePosition found), (Nat.eqb found sourceCurrent);reflexivity.
 - apply nth_error_None in Slot;lia.
Qed.
End AguaLHoistNoteDecision.
Print Assumptions AguaLHoistNoteDecision.source_guard.
