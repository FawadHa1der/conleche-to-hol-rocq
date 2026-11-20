(** Exact source hit, return and scratch-open decisions in universe-list interning. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaUniverseListInternCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaUniverseListInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListInternControl.
Lemma one_zero_eqb : eqb (W 1) (W 0)=false. Proof. reflexivity. Qed.
Local Opaque U W eqb.
Theorem universe_list_hit_zero p k base s : locals s 4=W 0 -> step p k (universeListHit base) s=Ok (Normal,s).
Proof.
  intro Zero; cbn [universeListHit step evalC evalCmp evalE bind]; rewrite Zero,X64Words.eqb_refl; reflexivity.
Qed.
Theorem universe_list_hit_one p k base s : locals s 4=W 1 ->
  step p k (universeListHit base) s=Ok (Returned [add base (locals s 5)],s).
Proof.
  intro One; cbn [universeListHit step evalC evalCmp evalE bind]; rewrite One,one_zero_eqb; reflexivity.
Qed.
Theorem universe_list_return p k base s :
  step p k (universeListReturn base) s=Ok (Returned [add base (locals s 5)],s).
Proof. reflexivity. Qed.
Theorem universe_list_open_read s on : negb (eqb (readWord (heap s) (tier0 1) (W 1)) (W 0))=on ->
  forall out,evalC universeListOpen s=Ok out -> out=on.
Proof.
  intros Open out; cbn [universeListOpen evalC evalCmp evalE bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tier0 1)) (U (W 1))) as [value|] eqn:Read;
    cbn [bind]; [|discriminate].
  unfold readWord,getD in Open; rewrite Read in Open; intro Result; injection Result as Same; congruence.
Qed.
End AguaLArenaUniverseListInternControl.
