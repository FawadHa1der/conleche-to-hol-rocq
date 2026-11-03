(** Compute every gen check selector from the actual forward analysis. The
    connection contains data only; omitted-check bounds are derived below
    from Holds and ordinary minimum array-length facts. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCompileExpr AguaLGen AguaLBce AguaLBceFacts AguaLBceBounds.
Import X64Words AguaLCompileExpr AguaLGen AguaLBce AguaLBceFacts AguaLBceBounds.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLBceConnect.
Definition analyzed core minimum table fa := AguaLGen.Context core minimum table
  (fun a i=>negb (safeIdx fa (Some (KB a)) i 0))
  (fun a i mn=>negb (safeIdx fa (Some (KW a)) i mn))
  (fun a t i mn=>negb (safeIdx fa (keyT a t) i mn))
  (fun a t i mn=>negb (safeIdx fa (key32 a t) i mn))
  (fun i n=>negb (safeIdx fa None i n)).
Definition MinimumFacts c l := forall a,
  Z.of_nat (minimumWords c a)<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)).
Lemma keyT_length a t k l u : keyT a t=Some k -> AguaL.evalE t l=AguaL.Ok u ->
  keyLength l k=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))).
Proof.
  destruct t; cbn [keyT]; intros K E.
  { inversion K; subst k; cbn [AguaL.evalE] in E; inversion E; subst u; reflexivity. }
  all: try match type of K with (if ?test then _ else _)=_ => destruct test end;
    try discriminate; inversion K; subst k; cbn [keyLength]; rewrite E; reflexivity.
Qed.
Lemma key32_length a t k l u : key32 a t=Some k -> AguaL.evalE t l=AguaL.Ok u ->
  keyLength l k=2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))).
Proof.
  destruct t; cbn [key32]; intros K E.
  { inversion K; subst k; cbn [AguaL.evalE] in E; inversion E; subst u; reflexivity. }
  all: try match type of K with (if ?test then _ else _)=_ => destruct test end;
    try discriminate; inversion K; subst k; cbn [keyLength]; rewrite E; reflexivity.
Qed.
Theorem minimum_tier c l a u : MinimumFacts c l ->
  Z.of_nat (minimumTier c a)<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))).
Proof.
  intros Min; pose proof (Min (AguaL.tier0 a)) as Low; pose proof (Min (AguaL.Tiered a true)) as High.
  unfold minimumTier; rewrite Nat2Z.inj_min; unfold AguaL.tierA.
  destruct (negb (Z.eqb (Z.land (U u) 1) 0)); unfold AguaL.tier0 in Low|-*; lia.
Qed.
Theorem check_byte_omitted core minimum table fa l a i j : FHolds fa l ->
  checkByte (analyzed core minimum table fa) a i=false -> AguaL.evalE i l=AguaL.Ok j ->
  U j<Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)).
Proof.
  intros H Check E; cbn [analyzed checkByte] in Check; apply Bool.negb_false_iff in Check.
  eapply safeIdx_sound; [exact Check|exact H|lia| |exact E].
  intros k K; inversion K; reflexivity.
Qed.
Theorem check_word_omitted core minimum table fa l a i mn j : FHolds fa l ->
  Z.of_nat mn<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)) ->
  checkWord (analyzed core minimum table fa) a i mn=false -> AguaL.evalE i l=AguaL.Ok j ->
  U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)).
Proof.
  intros H Min Check E; cbn [analyzed checkWord] in Check; apply Bool.negb_false_iff in Check.
  eapply safeIdx_sound; [exact Check|exact H|exact Min| |exact E].
  intros k K; inversion K; reflexivity.
Qed.
Theorem check_tier_omitted core minimum table fa l a t i mn u j : FHolds fa l ->
  Z.of_nat mn<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  checkTier (analyzed core minimum table fa) a t i mn=false ->
  AguaL.evalE t l=AguaL.Ok u -> AguaL.evalE i l=AguaL.Ok j ->
  U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))).
Proof.
  intros H Min Check T E; cbn [analyzed checkTier] in Check; apply Bool.negb_false_iff in Check.
  eapply safeIdx_sound; [exact Check|exact H|exact Min| |exact E].
  intros k K; rewrite (@keyT_length a t k l u K T); reflexivity.
Qed.
Theorem check_packed_omitted core minimum table fa l a t i mn u j : FHolds fa l ->
  Z.of_nat mn<=2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  checkPacked (analyzed core minimum table fa) a t i mn=false ->
  AguaL.evalE t l=AguaL.Ok u -> AguaL.evalE i l=AguaL.Ok j ->
  U j<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))).
Proof.
  intros H Min Check T E; cbn [analyzed checkPacked] in Check; apply Bool.negb_false_iff in Check.
  eapply safeIdx_sound; [exact Check|exact H|exact Min| |exact E].
  intros k K; rewrite (@key32_length a t k l u K T); reflexivity.
Qed.
Theorem check_rom_omitted core minimum table fa l i n j : FHolds fa l ->
  checkRom (analyzed core minimum table fa) i n=false -> AguaL.evalE i l=AguaL.Ok j -> U j<Z.of_nat n.
Proof.
  intros H Check E; cbn [analyzed checkRom] in Check; apply Bool.negb_false_iff in Check.
  eapply safeIdx_sound; [exact Check|exact H|reflexivity|intros k K; discriminate|exact E].
Qed.
Print Assumptions check_packed_omitted.
End AguaLBceConnect.
