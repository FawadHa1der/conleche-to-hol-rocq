(** Expressions and conditions can report only bounds errors. Fuel, calls,
    and explicit abort codes belong to the command interpreter. *)
From ConLeche Require Import AguaL.
Set Implicit Arguments.
Module AguaLBoundsOnly.
Definition BoundsOnly {A} (r : AguaL.result A) := match r with
  | AguaL.Ok _=>True | AguaL.Error err=>err=AguaL.OutOfBounds end.
Lemma bounds_bind A B (r : AguaL.result A) (f : A -> AguaL.result B) :
  BoundsOnly r -> (forall v,BoundsOnly (f v)) -> BoundsOnly (AguaL.bind r f).
Proof. destruct r; cbn [AguaL.bind BoundsOnly]; auto. Qed.
Lemma bounds_map A B (f : A -> B) r : BoundsOnly r -> BoundsOnly (AguaL.mapResult f r).
Proof. intros H; apply bounds_bind; [exact H|intros; exact I]. Qed.
Lemma bounds_checked A (x : option A) : BoundsOnly (AguaL.checked x).
Proof. destruct x; cbn [AguaL.checked BoundsOnly]; auto. Qed.
Lemma bounds_byte m a i : BoundsOnly (AguaL.ld8 m a i).
Proof. apply bounds_map,bounds_checked. Qed.
Lemma bounds_word m a i : BoundsOnly (AguaL.ld64 m a i).
Proof. apply bounds_checked. Qed.
Lemma bounds_rom xs i : BoundsOnly (AguaL.ldc xs i).
Proof. apply bounds_map,bounds_checked. Qed.
Lemma bounds_packed m a i : BoundsOnly (AguaL.ld32 m a i).
Proof. apply bounds_bind; [apply bounds_checked|intros; exact I]. Qed.
Lemma bounds_block m s i : BoundsOnly (AguaL.ld8x8 m s i).
Proof. unfold AguaL.ld8x8; destruct (BinInt.Z.leb _ _); cbn [BoundsOnly]; auto. Qed.
Theorem evalE_bounds_only e l : BoundsOnly (AguaL.evalE e l).
Proof.
  induction e; cbn [AguaL.evalE]; try exact I;
    repeat (apply bounds_bind; [assumption|intro]); try exact I;
    auto using bounds_byte,bounds_word,bounds_rom,bounds_packed,bounds_block.
  apply bounds_bind; [apply bounds_word|intros; exact I].
Qed.
Theorem evalC_bounds_only c l : BoundsOnly (AguaL.evalC c l).
Proof.
  induction c; cbn [AguaL.evalC].
  - apply bounds_bind; [apply evalE_bounds_only|intro]; apply bounds_bind; [apply evalE_bounds_only|intros; exact I].
  - apply bounds_bind; [exact IHc1|intros []; [exact IHc2|exact I]].
  - apply bounds_bind; [exact IHc1|intros []; [exact I|exact IHc2]].
  - apply bounds_bind; [exact IHc|intros; exact I].
Qed.
Corollary evalE_error_is_bounds e l err : AguaL.evalE e l=AguaL.Error err -> err=AguaL.OutOfBounds.
Proof. intro E; pose proof (evalE_bounds_only e l) as B; rewrite E in B; exact B. Qed.
Corollary evalC_error_is_bounds c l err : AguaL.evalC c l=AguaL.Error err -> err=AguaL.OutOfBounds.
Proof. intro E; pose proof (evalC_bounds_only c l) as B; rewrite E in B; exact B. Qed.
Print Assumptions evalE_error_is_bounds.
End AguaLBoundsOnly.
