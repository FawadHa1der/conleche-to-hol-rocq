(** Composable exact ordered-note effects, including interleaved visited
    writes. This packages the same count and full-memory correspondence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLHoistSeenOnly AguaLHoistNotesFold AguaLHoistNotesCongruence.
Import ListNotations X64Words AguaL AguaLHoistSeenOnly AguaLHoistNotesFold.
Unset Implicit Arguments.
Module AguaLHoistNoteEffect.
Definition Effect table index current target stack words count before finalCount after:=
 finalCount=fst(notes table index current target stack words count before)/\
 SeenOnly(snd(notes table index current target stack words count before))after.
Theorem empty table index current target stack count m:Effect table index current target stack[]count m count m.
Proof. split;[reflexivity|apply AguaLHoistSeenOnly.refl]. Qed.
Theorem append table index current target stack left right count first middleCount middle finalCount last:
 Effect table index current target stack left count first middleCount middle->
 Effect table index current target stack right middleCount middle finalCount last->
 Effect table index current target stack(left++right)count first finalCount last.
Proof.
 intros[FirstCount FirstFrame][LastCount LastFrame].
 destruct(notes table index current target stack left count first)as[nextCount nextMemory]eqn:First;
 cbn[fst snd]in FirstCount,FirstFrame;subst middleCount.
 destruct(AguaLHoistNotesCongruence.ordered table index current target stack right nextCount nextMemory middle FirstFrame)
 as[SameCount SameMemory].
 unfold Effect;rewrite AguaLHoistNotesFold.append,First;cbn[fst snd];split.
 - rewrite <-SameCount;exact LastCount.
 - exact(AguaLHoistSeenOnly.trans _ _ _ SameMemory LastFrame).
Qed.
Theorem visited_prefix table index current target stack words count first middle finalCount last:
 SeenOnly first middle->Effect table index current target stack words count middle finalCount last->
 Effect table index current target stack words count first finalCount last.
Proof.
 intros Prefix[Count Frame].
 destruct(AguaLHoistNotesCongruence.ordered table index current target stack words count first middle Prefix)
 as[SameCount SameMemory];split.
 - rewrite <-SameCount;exact Count.
 - exact(AguaLHoistSeenOnly.trans _ _ _ SameMemory Frame).
Qed.
End AguaLHoistNoteEffect.
Print Assumptions AguaLHoistNoteEffect.append.
