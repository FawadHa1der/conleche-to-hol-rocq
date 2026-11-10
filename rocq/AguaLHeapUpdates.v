(** Store, copy and local-update preservation of the finite heap relation.
    All concrete source updates, including overlapping copies, are retained. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLTable AguaLHeapRestriction.
Import ListNotations X64Words AguaLTable AguaLHeapRestriction.
Set Implicit Arguments.
Module AguaLHeapUpdates.
Theorem heap_set8 t m n a i v : HeapEq t m n -> dom8 t a=true -> HeapEq t (AguaL.set8 m a i v) (AguaL.set8 n a i v).
Proof.
  intros Eq Dom; constructor; cbn [AguaL.set8 AguaL.bytes AguaL.words AguaL.globals].
  - intros q Query; rewrite (heap_eq_bytes Eq a Dom),(heap_eq_bytes Eq q Query); reflexivity.
  - apply (heap_eq_words Eq).
  - apply (heap_eq_globals Eq).
Qed.
Theorem heap_set64 t m n a i v : HeapEq t m n -> dom64 t a=true -> HeapEq t (AguaL.set64 m a i v) (AguaL.set64 n a i v).
Proof.
  intros Eq Dom; constructor; cbn [AguaL.set64 AguaL.bytes AguaL.words AguaL.globals].
  - apply (heap_eq_bytes Eq).
  - intros q Query; rewrite (heap_eq_words Eq a Dom),(heap_eq_words Eq q Query); reflexivity.
  - apply (heap_eq_globals Eq).
Qed.
Theorem heap_global t m n g v : HeapEq t m n -> HeapEq t (AguaL.setGlobal m g v) (AguaL.setGlobal n g v).
Proof.
  intro Eq; constructor; cbn [AguaL.setGlobal AguaL.bytes AguaL.words AguaL.globals].
  - apply (heap_eq_bytes Eq).
  - apply (heap_eq_words Eq).
  - intro q; rewrite (heap_eq_globals Eq q); reflexivity.
Qed.
Theorem heap_set32 t m n a i v : HeapEq t m n -> dom64 t a=true -> HeapEq t (AguaL.set32 m a i v) (AguaL.set32 n a i v).
Proof. intros Eq Dom; unfold AguaL.set32; rewrite (heap_eq_words Eq a Dom); apply heap_set64; assumption. Qed.
Theorem heap_copy64 t m n d di s si count : HeapEq t m n -> dom64 t d=true -> dom64 t s=true ->
  HeapEq t (AguaL.copy64 m d di s si count) (AguaL.copy64 n d di s si count).
Proof.
  revert m n di si; induction count as [|count IH]; intros m n di si Eq Dest Source; [exact Eq|].
  cbn [AguaL.copy64]; rewrite (heap_eq_words Eq s Source); apply IH; try assumption; apply heap_set64; assumption.
Qed.
Theorem heap_copy8w t m n d di bs si count : HeapEq t m n -> dom64 t d=true ->
  HeapEq t (AguaL.copy8w m d di bs si count) (AguaL.copy8w n d di bs si count).
Proof.
  revert m n di si; induction count as [|count IH]; intros m n di si Eq Dest; [exact Eq|].
  cbn [AguaL.copy8w]; apply IH; try assumption; apply heap_set64; assumption.
Qed.
Lemma state_set_loc t a b x v : StateEq t a b -> StateEq t (AguaL.setLoc a x v) (AguaL.setLoc b x v).
Proof. intros [Heap Locals]; split; [exact Heap|intro q; cbn [AguaL.setLoc AguaL.locals]; rewrite Locals; reflexivity]. Qed.
Lemma state_set_heap t a b m n : StateEq t a b -> HeapEq t m n -> StateEq t (AguaL.setHeap a m) (AguaL.setHeap b n).
Proof. intros [Heap Locals] New; split; assumption. Qed.
Lemma state_set_locs t a b xs vs : StateEq t a b -> StateEq t (AguaL.setLocs a xs vs) (AguaL.setLocs b xs vs).
Proof. revert a b vs; induction xs as [|x xs IH]; intros a b vs Eq; [exact Eq|]. cbn [AguaL.setLocs]; apply IH,state_set_loc,Eq. Qed.
Print Assumptions heap_copy64.
End AguaLHeapUpdates.
