(** Induct on the prefix already compared, without unrolling the
    21,375 copies of the loop. Each equal byte costs seventeen steps.
    A differing byte reaches ca_error from the head in thirteen. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CheckAPinBytes X64CheckAPinStart
  X64PinLoopFrame X64PinLoopHead X64PinLoopTail X64PinLoopExit
  AguaLPhysicalLayout AguaLPinPrefix AguaLCheckLoadedCapacity AguaLCheckLoadedPins
  AguaCheckerTable AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64CheckAPinBytes X64CheckAPinStart
  X64PinLoopFrame X64PinLoopHead X64PinLoopTail X64PinLoopExit
  AguaLPhysicalLayout AguaLCheckLoadedCapacity AguaLCheckLoadedPins.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64PinLoopRun.
Local Opaque loaded checkerTable AguaCheckerInlinedData0001 pinRun.

Definition Matches (pins rom:list byte) (n:nat) :=
  forall j, (j<n)%nat -> exists x, nth_error pins j = Some x /\ nth_error rom j = Some x.
Definition Mismatch (pins rom:list byte) (j:nat) :=
  Matches pins rom j /\ exists x y, nth_error pins j = Some x /\
    nth_error rom j = Some y /\ UB x <> UB y.

Lemma compare_prefix (rom pins:list byte) : (List.length rom <= List.length pins)%nat ->
  (exists extra, pins = rom ++ extra) \/
  (exists j, (j<List.length rom)%nat /\ Mismatch pins rom j).
Proof.
  revert pins. induction rom as [|y ys IH]; intros pins Size.
  - left. exists pins. reflexivity.
  - destruct pins as [|x xs]; cbn [List.length] in Size; [lia|].
    destruct (Z.eq_dec (UB x) (UB y)) as [Eq|Ne].
    + assert (x=y) by (apply AguaLPinPrefix.byte_word_injective; now rewrite Eq).
      subst x. destruct (IH xs ltac:(lia)) as [[extra Full]|[j [Bound [Before Bad]]]].
      * left. exists extra. now rewrite Full.
      * right. exists (Datatypes.S j). split; [cbn [List.length]; lia|].
        split; [|exact Bad]. intros [|k] K.
        -- exists y. split; reflexivity.
        -- apply Before. lia.
    + right. exists 0%nat. split; [cbn [List.length]; lia|].
      split; [intros k K; lia|]. exists x,y. exact (conj eq_refl (conj eq_refl Ne)).
Qed.

Lemma matched_app (rom extra:list byte) :
  Matches (rom ++ extra) rom (List.length rom).
Proof.
  intros j Bound. rewrite nth_error_app1 by exact Bound.
  apply nth_error_Some in Bound. destruct (nth_error rom j) as [x|]; [|contradiction].
  exists x. split; reflexivity.
Qed.

Lemma pin_walk b G input pins i k n Q d :
  LayoutOk G -> layoutTable G = checkerTable -> PinOffStack b G ->
  Z.of_nat (List.length pins) < wordModulus -> (21375 <= List.length pins)%nat ->
  (i+k <= 21375)%nat -> Matches pins AguaCheckerInlinedData0001 (i+k) ->
  LoopFrame G (loaded input pins) d i -> PinImage b (dmem d) ->
  (forall t, PinKeeps d t -> LoopFrame G (loaded input pins) t (i+k) -> PinImage b (dmem t) ->
    pinRun b n Q (State t (pinOffset b 61))) ->
  pinRun b (k*17+n) Q (State d (pinOffset b 61)).
Proof.
  intros Layout Table Apart Fit Long. revert d i.
  induction k as [|k IH]; intros d i Bound Same Frame Image Next.
  - rewrite Nat.add_0_r in Next. exact (Next d (keeps_refl d) Frame Image).
  - destruct (Same i ltac:(lia)) as [x [Pin Rom]].
    replace (Datatypes.S k * 17 + n)%nat with (13+(4+(k*17+n)))%nat by lia.
    apply (pin_loop_head b G input pins d i x x (4+(k*17+n))%nat Q Table Fit Long
      ltac:(lia) Pin Rom Frame Image).
    intros t Dt Keep Bytes. rewrite Z.eqb_refl.
    apply (pin_loop_next b G (loaded input pins) t i (k*17+n)%nat Q Layout Apart
      ltac:(lia) Keep Bytes).
    intros u Tu Step Code. eapply (IH u (Datatypes.S i)); [lia| |exact Step|exact Code|].
    + now replace (Datatypes.S i+k)%nat with (i+Datatypes.S k)%nat by lia.
    + replace (Datatypes.S i+k)%nat with (i+Datatypes.S k)%nat by lia.
      intros v Uv. apply Next. exact (keeps_trans d u v (keeps_trans d t u Dt Tu) Uv).
Qed.

Definition loopSteps := (List.length AguaCheckerInlinedData0001 * 17 + 6)%nat.

Lemma pin_length_nat : List.length AguaCheckerInlinedData0001 = 21375%nat.
Proof. apply Nat2Z.inj. rewrite pin_rom_size. vm_compute. reflexivity. Qed.

Theorem pin_match b G input pins extra d :
  LayoutOk G -> layoutTable G = checkerTable -> PinOffStack b G ->
  Z.of_nat (List.length pins) < wordModulus -> pins = AguaCheckerInlinedData0001 ++ extra ->
  LoopFrame G (loaded input pins) d 0 -> PinImage b (dmem d) ->
  pinRun b loopSteps (ReachedPresize b G (loaded input pins) d) (State d (pinOffset b 61)).
Proof.
  intros Layout Table Apart Fit Equal Frame Bytes.
  pose proof pin_rom_size as Size.
  apply (pin_walk b G input pins 0 (List.length AguaCheckerInlinedData0001) 6
    (ReachedPresize b G (loaded input pins) d) d Layout Table Apart Fit).
  - rewrite Equal, List.length_app, pin_length_nat. apply Nat.le_add_r.
  - rewrite pin_length_nat. apply Nat.le_refl.
  - rewrite Equal. apply matched_app.
  - exact Frame.
  - exact Bytes.
  - intros t Dt Keep Image.
    exact (pin_loop_exit b G (loaded input pins) d t _ Layout Apart Size Dt Keep Image).
Qed.

Definition PinFailed b G m j s :=
  pc s = pinErrorPC b /\ LoopFrame G m (machine s) j /\ PinImage b (dmem (machine s)).

Theorem pin_mismatch b G input pins j d :
  LayoutOk G -> layoutTable G = checkerTable -> PinOffStack b G ->
  Z.of_nat (List.length pins) < wordModulus -> (21375 <= List.length pins)%nat ->
  (j < List.length AguaCheckerInlinedData0001)%nat -> Mismatch pins AguaCheckerInlinedData0001 j ->
  LoopFrame G (loaded input pins) d 0 -> PinImage b (dmem d) ->
  pinRun b (j*17+13) (PinFailed b G (loaded input pins) j) (State d (pinOffset b 61)).
Proof.
  intros Layout Table Apart Fit Long Index [Same [x [y [Pin [Rom Diff]]]]] Frame Bytes.
  rewrite pin_length_nat in Index.
  apply (pin_walk b G input pins 0 j 13 (PinFailed b G (loaded input pins) j)
    d Layout Table Apart Fit Long ltac:(lia) Same Frame Bytes).
  intros t _ Keep Image.
  apply (pin_loop_head b G input pins t j x y 0 (PinFailed b G (loaded input pins) j)
    Table Fit Long ltac:(lia) Pin Rom Keep Image).
  intros u _ After Code. rewrite (proj2 (Z.eqb_neq _ _) Diff).
  exact (conj eq_refl (conj After Code)).
Qed.

Lemma pin_step_count : Z.of_nat loopSteps = 363381 /\
  11934 + 7 + Z.of_nat loopSteps = 375322.
Proof.
  unfold loopSteps. rewrite Nat2Z.inj_add, Nat2Z.inj_mul, pin_rom_size. split; reflexivity.
Qed.
End X64PinLoopRun.
Print Assumptions X64PinLoopRun.pin_match.
Print Assumptions X64PinLoopRun.pin_mismatch.
