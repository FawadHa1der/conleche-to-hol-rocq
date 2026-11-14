(** Consumed suffix and scalar bounds for the exact source escape step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanEscapeStep.
Import ListNotations ScanTypes.
Set Implicit Arguments.
Module ScanEscapeStepFacts.

Lemma hexVal_bound c v : Scan.hexVal c = Some v -> v < 16.
Proof.
  unfold Scan.hexVal, Scan.inRange.
  destruct ((48 <=? c) && (c <=? 57)) eqn:H.
  - intro E; inversion E; apply andb_true_iff in H as [lo hi].
    apply Nat.leb_le in lo; apply Nat.leb_le in hi; lia.
  - destruct ((65 <=? c) && (c <=? 70)) eqn:H'.
    + intro E; inversion E; apply andb_true_iff in H' as [lo hi].
      apply Nat.leb_le in lo; apply Nat.leb_le in hi; lia.
    + destruct ((97 <=? c) && (c <=? 102)) eqn:H''; [|discriminate].
      intro E; inversion E; apply andb_true_iff in H'' as [lo hi].
      apply Nat.leb_le in lo; apply Nat.leb_le in hi; lia.
Qed.

Lemma hex4_bound a b c d v : Scan.hex4 a b c d = Some v -> v < 65536.
Proof.
  unfold Scan.hex4.
  destruct (Scan.hexVal a) as [va|] eqn:A; [|discriminate].
  destruct (Scan.hexVal b) as [vb|] eqn:B; [|discriminate].
  destruct (Scan.hexVal c) as [vc|] eqn:C; [|discriminate].
  destruct (Scan.hexVal d) as [vd|] eqn:D; [|discriminate].
  intro E; inversion E. pose proof (hexVal_bound a A); pose proof (hexVal_bound b B).
  pose proof (hexVal_bound c C); pose proof (hexVal_bound d D).
  change (va*4096+vb*256+vc*16+vd < 16*4096); lia.
Qed.

Lemma surrogate_cases v r :
  ScanEscapeStep.surrogate v r = (65533,r) \/
  exists w, ScanEscapeStep.surrogate v r =
    ((v mod 1024)*1024+(w mod 1024)+65536,skipn 6 r).
Proof.
  unfold ScanEscapeStep.surrogate.
  destruct r as [|x r]; [left; reflexivity|].
  do 92 (destruct x as [|x]; [left; reflexivity|]).
  destruct x as [|x]; [|left; reflexivity].
  destruct r as [|y r]; [left; reflexivity|].
  do 117 (destruct y as [|y]; [left; reflexivity|]).
  destruct y as [|y]; [|left; reflexivity].
  destruct r as [|a [|b [|c [|d r]]]]; try (left; reflexivity).
  destruct (Nat.eqb a 100 || Nat.eqb a 68); [|left; reflexivity].
  destruct (Scan.hex4 a b c d) as [w|]; [|left; reflexivity].
  destruct (56320 <=? w); [right; exists w|left]; reflexivity.
Qed.

Lemma surrogate_suffix v r : exists pre, r = pre ++ snd (ScanEscapeStep.surrogate v r).
Proof.
  destruct (surrogate_cases v r) as [same|[w consumed]]; rewrite ?same, ?consumed; cbn [snd].
  - exists []; reflexivity.
  - exists (firstn 6 r); symmetry; apply firstn_skipn.
Qed.

Lemma surrogate_bound v r : fst (ScanEscapeStep.surrogate v r) < 1114112.
Proof.
  destruct (surrogate_cases v r) as [same|[w consumed]]; rewrite ?same, ?consumed; cbn [fst].
  - change (16*4096-3 < 272*4096); lia.
  - change ((v mod 1024)*1024+(w mod 1024)+16*4096 < 272*4096).
    pose proof (Nat.mod_upper_bound v 1024 ltac:(lia)).
    pose proof (Nat.mod_upper_bound w 1024 ltac:(lia)); lia.
Qed.

Lemma unicode_suffix r cp last : ScanEscapeStep.unicode r = Some (cp,last) ->
  exists pre, r = pre ++ last.
Proof.
  unfold ScanEscapeStep.unicode.
  destruct r as [|a [|b [|c [|d rest]]]]; try discriminate.
  destruct (Scan.hex4 a b c d) as [v|]; [|discriminate].
  destruct ((v <? 55296) || (57344 <=? v)).
  - intro E; inversion E; exists [a;b;c;d]; reflexivity.
  - destruct (56320 <=? v).
    + intro E; inversion E; exists [a;b;c;d]; reflexivity.
    + intro E; injection E as E. pose proof (surrogate_suffix v rest) as [pre suffix].
      rewrite E in suffix; cbn [snd] in suffix. exists (a::b::c::d::pre).
      cbn [app]; now rewrite <- suffix.
Qed.

Lemma unicode_bound r cp last : ScanEscapeStep.unicode r = Some (cp,last) -> cp < 1114112.
Proof.
  unfold ScanEscapeStep.unicode.
  destruct r as [|a [|b [|c [|d rest]]]]; try discriminate.
  destruct (Scan.hex4 a b c d) as [v|] eqn:H; [|discriminate].
  destruct ((v <? 55296) || (57344 <=? v)).
  - intro E; inversion E; subst cp last; pose proof (hex4_bound a b c d H) as bound.
    change (v < 16*4096) in bound. change (v < 272*4096); lia.
  - destruct (56320 <=? v).
    + intro E; inversion E; subst cp last; change (16*4096-3 < 272*4096); lia.
    + intro E; injection E as E. pose proof (surrogate_bound v rest).
      rewrite E in H0; exact H0.
Qed.

Theorem afterSlash_suffix d r cp last : ScanEscapeStep.afterSlash d r = Some (cp,last) ->
  exists pre, r = pre ++ last.
Proof.
  unfold ScanEscapeStep.afterSlash.
  destruct (Scan.simpleEscape d) as [v|].
  - intro E; inversion E; exists []; reflexivity.
  - destruct (Nat.eqb d 117); [apply unicode_suffix|discriminate].
Qed.

Theorem afterSlash_bound d r cp last : ScanEscapeStep.afterSlash d r = Some (cp,last) -> cp < 1114112.
Proof.
  unfold ScanEscapeStep.afterSlash.
  destruct (Scan.simpleEscape d) as [v|] eqn:E.
  - intro H; inversion H; subst cp last; pose proof (ScanEscapeStep.simple_ascii d E).
    change (v < 272*4096); lia.
  - destruct (Nat.eqb d 117); [apply unicode_bound|discriminate].
Qed.

Theorem step_progress input output rest : ScanEscapeStep.step input = ScanEscapeStep.Emit output rest ->
  length rest < length input /\ exists pre, input = pre ++ rest.
Proof.
  destruct input as [|c tail]; [discriminate|].
  unfold ScanEscapeStep.step. destruct (Nat.eqb c 92).
  - destruct tail as [|d tail]; [discriminate|].
    destruct (ScanEscapeStep.afterSlash d tail) as [[cp last]|] eqn:E; [|discriminate].
    intro H; inversion H; subst output rest.
    destruct (afterSlash_suffix d tail E) as [pre suffix].
    split; [rewrite suffix; cbn [length]; rewrite app_length; lia|].
    exists (c::d::pre); cbn [app]; now rewrite <- suffix.
  - intro H; inversion H; subst output rest.
    split; [cbn [length]; lia|exists [c]; reflexivity].
Qed.

End ScanEscapeStepFacts.
Print Assumptions ScanEscapeStepFacts.afterSlash_suffix.
Print Assumptions ScanEscapeStepFacts.afterSlash_bound.
Print Assumptions ScanEscapeStepFacts.step_progress.
