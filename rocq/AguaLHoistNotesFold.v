(** Ordered physical note effects. This fold keeps every name word in the
    actual visit order and threads both the machine counter and memory.
    Its connection to recursive walk execution is a separate obligation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLHoistIndexGet AguaLHoistNote
 AguaLHoistFrame AguaLHoistMemoRelation AguaLHoistNoteFrame.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLHoistIndexGet AguaLHoistNote AguaLHoistFrame AguaLHoistMemoRelation.
Unset Implicit Arguments.
Module AguaLHoistNotesFold.
Fixpoint notes table index current target stack keys count m:word*mem:=match keys with
 |[] =>(count,m)
 |key::rest=>notes table index current target stack rest
   (noteCount m index current target count(indexResult table key))
   (noteMemory m index current target stack count(indexResult table key))
 end.
Theorem append table index current target stack left right count m:
 notes table index current target stack(left++right)count m=
 let intermediate:=notes table index current target stack left count m in
 notes table index current target stack right(fst intermediate)(snd intermediate).
Proof. revert count m;induction left as[|key rest IH];intros count m;cbn[notes app];[reflexivity|apply IH]. Qed.
Theorem frame table index current target stack keys count m:
 HoistFrame m(snd(notes table index current target stack keys count m)).
Proof.
 revert count m;induction keys as[|key rest IH];intros count m;cbn[notes snd].
 - apply AguaLHoistFrame.refl.
 - eapply AguaLHoistFrame.trans;[apply AguaLHoistNoteFrame.frame|apply IH].
Qed.
Theorem memo schema table index current target stack keys count m relation:
 memoArray schema<>200%nat->HoistSparseRelation schema m relation->
 HoistSparseRelation schema(snd(notes table index current target stack keys count m))relation.
Proof.
 intros Other;revert count m;induction keys as[|key rest IH];intros count m Before;cbn[notes snd].
 - exact Before.
 - apply IH;apply AguaLHoistNoteFrame.sparse;assumption.
Qed.
End AguaLHoistNotesFold.
Print Assumptions AguaLHoistNotesFold.append.
