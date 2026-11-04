(** The source heap has empty arrays outside the finite compiler table.
    WF-selected stores/copies preserve this domain. Together with TableState
    it derives the all-array view required by the concrete copy-loop proof. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLHeapView AguaLWordArrays AguaLTable AguaLTableState AguaLHeapUpdateDomains.
Import ListNotations X64Words X64 AguaLHeapView AguaLWordArrays AguaLTable AguaLTableState AguaLHeapUpdateDomains.
Set Implicit Arguments.
Module AguaLDeclaredHeap.
Record DeclaredHeap t m : Prop := {
  declared_bytes : forall a,dom8 t a=false -> AguaL.bytes m a=[];
  declared_words : forall a,dom64 t a=false -> AguaL.words m a=[]
}.
Theorem declared_byte_update t m m' a : DeclaredHeap t m -> dom8 t a=true -> ByteHeapUpdate m m' a -> DeclaredHeap t m'.
Proof.
  intros Domain InTable Update; constructor.
  - intros b Outside; rewrite (byte_update_other Update); [apply (declared_bytes Domain),Outside|intro Eq; subst b; congruence].
  - intros b Outside; rewrite (byte_update_words Update); apply (declared_words Domain),Outside.
Qed.
Theorem declared_word_update t m m' a : DeclaredHeap t m -> dom64 t a=true -> WordHeapUpdate m m' a -> DeclaredHeap t m'.
Proof.
  intros Domain InTable Update; constructor.
  - intros b Outside; rewrite (word_update_bytes Update); apply (declared_bytes Domain),Outside.
  - intros b Outside; rewrite (word_update_other Update); [apply (declared_words Domain),Outside|intro Eq; subst b; congruence].
Qed.
Theorem declared_word_arrays c t w l d : DeclaredHeap t (AguaL.heap l) -> TableState c t w l d ->
  WordArraysAt (wordBase w) (AguaL.heap l) (dmem d).
Proof.
  intros Domain State a; destruct (dom64 t a) eqn:Dom.
  - exact (wordContents (table_words State a Dom)).
  - rewrite (declared_words Domain a Dom); intros j v At; destruct j; discriminate.
Qed.
Theorem declared_arrays_fit c t w l d : DeclaredHeap t (AguaL.heap l) -> TableState c t w l d -> WordArraysFit (AguaL.heap l).
Proof.
  intros Domain State a; destruct (dom64 t a) eqn:Dom.
  - exact (wordLengthFits (table_words State a Dom)).
  - rewrite (declared_words Domain a Dom); cbn [List.length]; unfold wordModulus; lia.
Qed.
Lemma nonempty_word_declared t m a i : DeclaredHeap t m -> (i<List.length (AguaL.words m a))%nat -> dom64 t a=true.
Proof.
  intros Domain Bound; destruct (dom64 t a) eqn:Dom; [reflexivity|].
  rewrite (declared_words Domain a Dom) in Bound; cbn [List.length] in Bound; lia.
Qed.
Print Assumptions declared_word_arrays.
Print Assumptions declared_word_update.
End AguaLDeclaredHeap.
