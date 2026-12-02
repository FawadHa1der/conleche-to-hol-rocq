(** Ordered note folding commutes with changes confined to the visited
    memo; the resulting machine counter is exactly equal. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLHoistNote AguaLHoistSeenOnly AguaLHoistNotesFold.
Import ListNotations X64Words AguaL AguaLHoistNote AguaLHoistSeenOnly AguaLHoistNotesFold.
Unset Implicit Arguments.
Module AguaLHoistNotesCongruence.
Theorem guard first last index current target found:SeenOnly first last->
 noteGuard last index current target found=noteGuard first index current target found.
Proof. intro Frame;unfold noteGuard;rewrite(workspace _ _ _ Frame);reflexivity. Qed.
Theorem counter first last index current target count found:SeenOnly first last->
 noteCount last index current target count found=noteCount first index current target count found.
Proof. intro Frame;unfold noteCount;rewrite(guard _ _ _ _ _ _ Frame);reflexivity. Qed.
Theorem memory first last index current target stack count found:SeenOnly first last->
 SeenOnly(noteMemory first index current target stack count found)(noteMemory last index current target stack count found).
Proof.
 intro Frame;unfold noteMemory;rewrite(guard _ _ _ _ _ _ Frame).
 destruct(noteGuard first index current target found);[apply write_both,write_both;exact Frame|exact Frame].
Qed.
Theorem ordered table index current target stack keys count first last:SeenOnly first last->
 fst(notes table index current target stack keys count last)=fst(notes table index current target stack keys count first)/\
 SeenOnly(snd(notes table index current target stack keys count first))(snd(notes table index current target stack keys count last)).
Proof.
 revert count first last;induction keys as[|key rest IH];intros count first last Frame;cbn[notes fst snd].
 - split;[reflexivity|exact Frame].
 - rewrite(counter _ _ _ _ _ _ _ Frame);apply IH;apply memory;exact Frame.
Qed.
End AguaLHoistNotesCongruence.
Print Assumptions AguaLHoistNotesCongruence.ordered.
