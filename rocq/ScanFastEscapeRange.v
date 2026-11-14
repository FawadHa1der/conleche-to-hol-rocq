(** Nonnegative Unicode bounds on the actual UInt32 decoder results. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanEscapeStep ScanEscapeStepFacts
  ScanFastHexWord ScanFastHexSlice ScanFastSurrogateWord ScanFastEscapeOne.
Import ListNotations ScanTypes.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScanFastEscapeRange.
Lemma simple d cp : ScanFastEscapeOne.simple d=Some cp -> 0<=cp<128.
Proof.
  rewrite ScanFastEscapeOne.simple_refines.
  destruct (Scan.simpleEscape d) as [n|] eqn:E; [|discriminate].
  intro H; injection H as H; subst cp.
  pose proof (ScanEscapeStep.simple_ascii d E); lia.
Qed.
Lemma hex4 b j cp : ScanFastHexWord.hex4 b j=Some cp -> 0<=cp<65536.
Proof.
  rewrite ScanFastHexSlice.hex4_suffix.
  destruct (skipn j b) as [|a [|c [|d [|e rest]]]]; try discriminate.
  destruct (Scan.hex4 a c d e) as [n|] eqn:E; [|discriminate].
  intro H; injection H as H; subst cp.
  pose proof (ScanEscapeStepFacts.hex4_bound a c d e E) as bound.
  change (n<16*4096)%nat in bound; lia.
Qed.
Lemma continuation b j v : 0<=fst(ScanFastEscapeOne.continuation b j v)<1114112.
Proof.
  unfold ScanFastEscapeOne.continuation.
  repeat match goal with |- context [if ?x then _ else _] => destruct x end.
  all: try (cbn [fst];lia).
  all: match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [w|] end.
  all: try (cbn [fst];lia).
  destruct (w<?3072); cbn [fst]; [lia|].
  pose proof (ScanFastSurrogateWord.code_bounds v w); lia.
Qed.
Theorem success b j cp next : ScanFastEscapeOne.escape b j=Some(cp,next) -> 0<=cp<1114112.
Proof.
  unfold ScanFastEscapeOne.escape.
  destruct (ScanFastEscapeOne.simple _) as [v|] eqn:S.
  - intro H; injection H as H K; subst cp; pose proof(simple _ _ S);lia.
  - destruct (negb _); [discriminate|].
    destruct (ScanFastHexWord.hex4 _ _) as [v|] eqn:H; [|discriminate].
    destruct ((v<?55296)||(57344<=?v)).
    + intro E; injection E as E K; subst cp;pose proof(hex4 _ _ _ H);lia.
    + destruct (56320<=?v).
      * intro E; injection E as E K;subst cp;lia.
      * intro E; injection E as E.
        pose proof (continuation b (j+1+1+1+1+1+1)%nat v) as bound.
        rewrite E in bound; exact bound.
Qed.
End ScanFastEscapeRange.
Print Assumptions ScanFastEscapeRange.success.
