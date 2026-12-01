(** The complete original name-index traversal retains its remaining
    physical block-name sequence while updating only the separate memo. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores
 AguaLFrontNameMeaning AguaLDeclNameSequence AguaLHoistSourceIndex.
Import X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph AguaLArenaNameStores AguaLFrontNameMeaning AguaLDeclNameSequence AguaLHoistSourceIndex.
Unset Implicit Arguments.
Module AguaLHoistNameSequenceFrame.
Theorem frame graph m final base names:
 NameStores graph m->NameStores graph final->words final(tier0 68)=words m(tier0 68)->
 forall index,DeclNameSequence m base index names->DeclNameSequence final base index names.
Proof.
 intros Before After Array;induction names as[|name names IH];intros index Sequence;[exact I|].
 destruct Sequence as[Head Tail];split.
 - assert(Read:readWord final(tier0 68)(add(readWord final(tier0 68)(add base index))(W 1))=
     readWord m(tier0 68)(add(readWord m(tier0 68)(add base index))(W 1))).
   { unfold readWord;rewrite Array;reflexivity. }
   rewrite Read;apply(same_names graph m final Before After);exact Head.
 - apply IH;exact Tail.
Qed.
End AguaLHoistNameSequenceFrame.
Print Assumptions AguaLHoistNameSequenceFrame.frame.
