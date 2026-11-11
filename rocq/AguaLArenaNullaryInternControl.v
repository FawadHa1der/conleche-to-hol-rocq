(** Exact source hit, return and scratch-open decisions in nullary interning. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaNullaryInternCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaNullaryInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryInternControl.
Lemma one_zero_eqb : eqb (W 1) (W 0)=false. Proof. reflexivity. Qed.
Local Opaque U W eqb.
Theorem nullary_hit_zero p k base s : locals s 2=W 0 -> step p k (nullaryHit base) s=Ok (Normal,s).
Proof.
  intro Zero; cbn [nullaryHit step evalC evalCmp evalE bind]; rewrite Zero,X64Words.eqb_refl; reflexivity.
Qed.
Theorem nullary_hit_one p k base s : locals s 2=W 1 ->
  step p k (nullaryHit base) s=Ok (Returned [add base (locals s 3)],s).
Proof.
  intro One; cbn [nullaryHit step evalC evalCmp evalE bind]; rewrite One,one_zero_eqb; reflexivity.
Qed.
Theorem nullary_return p k base s :
  step p k (nullaryReturn base) s=Ok (Returned [add base (locals s 3)],s).
Proof. reflexivity. Qed.
Theorem nullary_open_read s on : negb (eqb (readWord (heap s) (tier0 1) (W 1)) (W 0))=on ->
  forall out,evalC nullaryOpen s=Ok out -> out=on.
Proof.
  intros Open out; cbn [nullaryOpen evalC evalCmp evalE bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tier0 1)) (U (W 1))) as [value|] eqn:Read;
    cbn [bind]; [|discriminate].
  unfold readWord,getD in Open; rewrite Read in Open; intro Result; injection Result as Same; congruence.
Qed.
Theorem find_result_locals s fd i j d :
  locals (setLocs s [2%nat;3%nat;4%nat;5%nat] [fd;i;j;d]) 0=locals s 0 /\
  locals (setLocs s [2%nat;3%nat;4%nat;5%nat] [fd;i;j;d]) 2=fd /\
  locals (setLocs s [2%nat;3%nat;4%nat;5%nat] [fd;i;j;d]) 3=i /\
  locals (setLocs s [2%nat;3%nat;4%nat;5%nat] [fd;i;j;d]) 4=j /\
  heap (setLocs s [2%nat;3%nat;4%nat;5%nat] [fd;i;j;d])=heap s.
Proof. repeat split; reflexivity. Qed.
End AguaLArenaNullaryInternControl.
