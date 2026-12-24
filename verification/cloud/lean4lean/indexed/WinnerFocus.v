(** Every nonfull mask admits one independent variant for each
    positive bit. Raise just that bit to hit the missing cut. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.

Fixpoint positions (w:word) :=
  match w with
  | [] => []
  | b::r => if b then length r :: positions r else positions r
  end.

Fixpoint focus (w:word) i h :=
  match w with
  | [] => []
  | b::r => focus r i h ++ [if b then if length r =? i then h else 1 else 0]
  end.

Lemma size w i : In i (positions w) -> i < length w.
Proof.
  induction w as [|[|] r ih];cbn [positions length In];intuition lia.
Qed.

Lemma number w : length (positions w) = weight w.
Proof. induction w as [|[|] r ih];cbn [length positions weight];auto. Qed.

Lemma fresh w : NoDup (positions w).
Proof.
  induction w as [|[|] r ih];cbn [positions];[constructor|constructor|exact ih].
  - intro m. pose proof (size m). lia.
  - exact ih.
Qed.

Lemma width w i h : length (focus w i h) = length w.
Proof. induction w;[reflexivity|cbn [focus length];rewrite length_app,IHw;cbn;lia]. Qed.

Lemma program w i h : 1 < h -> forall tail,
  let xs := focus w i h ++ tail in
  code (length w) xs = w /\
  val xs (other (length w) i) <= 1 /\
  val xs (peak (length w)) <= h /\
  (In i (positions w) -> val xs (peak (length w)) = h).
Proof.
  intro big. induction w as [|b r ih];intro tail;[cbn;intuition lia|].
  set (q := if b then if length r =? i then h else 1 else 0).
  cbn [focus length peak other code vlevel_eval positions]. rewrite <-app_assoc.
  fold q. cbn [app]. specialize (ih (q::tail)). cbv zeta in ih.
  assert (atbit : nth (length r) (focus r i h ++ q::tail) 0 = q).
  { rewrite <- (width r i h). apply nth_middle. }
  rewrite atbit. destruct ih as [mask [low [le high]]]. rewrite mask.
  unfold q in *. destruct b,(Nat.eqb_spec (length r) i);
    cbn [vlevel_eval Nat.ltb Nat.leb In];destruct h;intuition lia.
Qed.

Definition output d :=
  VLMax (strat_numeral (S d)) (VLMax (reference d) (gate d (VLParam d))).

Lemma payment d xs : 0 < val xs (peak d) ->
  val xs (reference d) = S (val xs (peak d) + weight (code d xs)).
Proof.
  unfold reference. cbn [vlevel_eval]. rewrite SupportLadder.price.
  unfold vlevel_imax_nat. destruct (val xs (peak d));lia.
Qed.

Theorem repairs w i : w <> repeat true (length w) -> In i (positions w) ->
  exists xs, leap (edit (length w) w i) (output (length w)) (S (length w)) xs.
Proof.
  intros notfull mem. destruct (sizes w) as [le [_ full]].
  assert (ne : weight w <> length w) by auto.
  assert (lt : weight w < length w) by lia.
  set (h := S (length w) - weight w). assert (big : 1 < h) by (unfold h;lia).
  set (xs := focus w i h ++ []). exists xs.
  destruct (program w i big []) as [mask [low [_ hit]]]. specialize (hit mem).
  fold xs in mask,low,hit.
  assert (base : val xs (reference (length w)) = S (S (length w))).
  { rewrite payment by lia. rewrite hit,mask. unfold h. lia. }
  assert (diff : val xs (edit (length w) w i) <> val xs (reference (length w))).
  { apply changed_iff. split;[exact mask|lia]. }
  pose proof (falls (length w) w i xs).
  split;[lia|]. unfold output. cbn [vlevel_eval]. lia.
Qed.

Print Assumptions size.
Print Assumptions number.
Print Assumptions fresh.
Print Assumptions width.
Print Assumptions program.
Print Assumptions payment.
Print Assumptions repairs.
