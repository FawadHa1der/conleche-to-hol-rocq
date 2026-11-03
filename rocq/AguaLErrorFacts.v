(** Arithmetic characterization of source array errors. These facts depend
    only on the finite arrays and unsigned indices, not on machine execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTemps.
Import X64Words AguaLTemps.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLErrorFacts.
Lemma getZ_none_bound A (xs : list A) i : 0<=i -> AguaL.getZ xs i=None -> Z.of_nat (List.length xs)<=i.
Proof.
  intros I E; rewrite <-(Z2Nat.id i I) in E; rewrite AguaL.getZ_nat in E.
  apply nth_error_None in E; lia.
Qed.
Lemma simple_total e l : isSimple e=true -> exists v,AguaL.evalE e l=AguaL.Ok v.
Proof. destruct e; cbn [isSimple AguaL.evalE]; intros H; try discriminate; eauto. Qed.
Lemma simple_no_error e l err : isSimple e=true -> AguaL.evalE e l<>AguaL.Error err.
Proof. intros S E; destruct (simple_total e l S) as [v V]; congruence. Qed.
Lemma byte_error m a i err : AguaL.ld8 m a i=AguaL.Error err ->
  Z.of_nat (List.length (AguaL.bytes m a))<=U i.
Proof.
  unfold AguaL.ld8,AguaL.mapResult,AguaL.checked; destruct (AguaL.getZ (AguaL.bytes m a) (U i)) eqn:E;
    [discriminate|]. intros _; apply getZ_none_bound; [apply (proj1 (U_range i))|exact E].
Qed.
Lemma word_error m a i err : AguaL.ld64 m a i=AguaL.Error err ->
  Z.of_nat (List.length (AguaL.words m a))<=U i.
Proof.
  unfold AguaL.ld64,AguaL.checked; destruct (AguaL.getZ (AguaL.words m a) (U i)) eqn:E;
    [discriminate|]. intros _; apply getZ_none_bound; [apply (proj1 (U_range i))|exact E].
Qed.
Lemma rom_error xs i err : AguaL.ldc xs i=AguaL.Error err -> Z.of_nat (List.length xs)<=U i.
Proof.
  unfold AguaL.ldc,AguaL.mapResult,AguaL.checked; destruct (AguaL.getZ xs (U i)) eqn:E;
    [discriminate|]. intros _; apply getZ_none_bound; [apply (proj1 (U_range i))|exact E].
Qed.
Lemma packed_error m a i err : AguaL.ld32 m a i=AguaL.Error err ->
  2*Z.of_nat (List.length (AguaL.words m a))<=U i.
Proof.
  unfold AguaL.ld32,AguaL.checked; destruct (AguaL.getZ (AguaL.words m a) (U i/2)) eqn:E;
    [discriminate|]. intros _.
  pose proof (U_range i) as I; assert (0<=U i/2) by (apply Z.div_pos; lia).
  pose proof (getZ_none_bound (AguaL.words m a) H E); pose proof (Z.mod_pos_bound (U i) 2 ltac:(lia));
    pose proof (Z.div_mod (U i) 2 ltac:(lia)); lia.
Qed.
Lemma half_error m a i high err :
  AguaL.mapResult (AguaL.half32b high) (AguaL.ld64 m a i)=AguaL.Error err ->
  Z.of_nat (List.length (AguaL.words m a))<=U i.
Proof.
  unfold AguaL.mapResult; destruct (AguaL.ld64 m a i) eqn:E; [discriminate|].
  intros _; eapply word_error; exact E.
Qed.
Lemma block_error m s i err : AguaL.ld8x8 m s i=AguaL.Error err ->
  Z.of_nat (List.length (AguaL.src8 m s))<U i+8.
Proof.
  unfold AguaL.ld8x8; destruct (U i+8<=?Z.of_nat (List.length (AguaL.src8 m s))) eqn:E;
    [discriminate|]; intros _; apply Z.leb_gt,E.
Qed.
Print Assumptions packed_error.
End AguaLErrorFacts.
