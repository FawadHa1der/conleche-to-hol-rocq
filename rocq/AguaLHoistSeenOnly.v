(** Exact memory equivalence modulo the physical visited memo and its
    two control words. Workspace, name index, source stores and sizes agree. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLBceState AguaLArenaWriteRecord.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLBceState AguaLArenaWriteRecord.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistSeenOnly.
Record SeenOnly before after:Prop:={
 seen_arrays:forall a,a<>tier0 75->a<>tier0 1->words after a=words before a;
 seen_control:forall i,i<>W 73->i<>W 74->readWord after(tier0 1)i=readWord before(tier0 1)i;
 seen_sizes:forall a,List.length(words after a)=List.length(words before a);
 seen_bytes:forall a,bytes after a=bytes before a;
 seen_globals:forall g,globals after g=globals before g
}.
Theorem refl m:SeenOnly m m.
Proof. constructor;intros;reflexivity. Qed.
Theorem sym before after:SeenOnly before after->SeenOnly after before.
Proof. intro Frame;constructor;intros;symmetry;[apply(seen_arrays _ _ Frame)|apply(seen_control _ _ Frame)|apply(seen_sizes _ _ Frame)|apply(seen_bytes _ _ Frame)|apply(seen_globals _ _ Frame)];assumption. Qed.
Theorem trans first middle last:SeenOnly first middle->SeenOnly middle last->SeenOnly first last.
Proof.
 intros A B;constructor.
 - intros a Other Control;rewrite(seen_arrays _ _ B a Other Control);exact(seen_arrays _ _ A a Other Control).
 - intros i First Second;rewrite(seen_control _ _ B i First Second);exact(seen_control _ _ A i First Second).
 - intro a;rewrite(seen_sizes _ _ B a);exact(seen_sizes _ _ A a).
 - intro a;rewrite(seen_bytes _ _ B a);exact(seen_bytes _ _ A a).
 - intro g;rewrite(seen_globals _ _ B g);exact(seen_globals _ _ A g).
Qed.
Theorem workspace first last address:SeenOnly first last->readWord last(tier0 200)address=readWord first(tier0 200)address.
Proof. intro Frame;unfold readWord;rewrite(seen_arrays _ _ Frame(tier0 200)ltac:(discriminate)ltac:(discriminate));reflexivity. Qed.
Theorem write_both first last address value:SeenOnly first last->
 SeenOnly(set64 first(tier0 200)address value)(set64 last(tier0 200)address value).
Proof.
 intro Frame;constructor.
 - intros a Other Control;unfold set64;cbn[words].
   destruct(tierEq a(tier0 200)).
   + rewrite(seen_arrays _ _ Frame(tier0 200)ltac:(discriminate)ltac:(discriminate));reflexivity.
   + exact(seen_arrays _ _ Frame a Other Control).
 - intros i First Second;unfold readWord;rewrite !words_set64_other by discriminate.
   exact(seen_control _ _ Frame i First Second).
 - intro a;rewrite !size_set64;exact(seen_sizes _ _ Frame a).
 - exact(seen_bytes _ _ Frame).
 - exact(seen_globals _ _ Frame).
Qed.
Theorem array_write m index value:SeenOnly m(set64 m(tier0 75)index value).
Proof.
 constructor.
 - intros a Other Control;apply words_set64_other;exact Other.
 - intros i First Second;unfold readWord;rewrite words_set64_other by discriminate;reflexivity.
 - apply size_set64.
 - intros;reflexivity.
 - intros;reflexivity.
Qed.
Theorem control_write m index value:index=W 73\/index=W 74->SeenOnly m(set64 m(tier0 1)index value).
Proof.
 intro Allowed;constructor.
 - intros a Other Control;apply words_set64_other;exact Control.
 - intros i First Second;apply read_word_set64_index;destruct Allowed as[->| ->];congruence.
 - apply size_set64.
 - intros;reflexivity.
 - intros;reflexivity.
Qed.
End AguaLHoistSeenOnly.
Print Assumptions AguaLHoistSeenOnly.write_both.
