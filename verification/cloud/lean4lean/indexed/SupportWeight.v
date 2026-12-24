(** Raising the largest enabled slot once for each positive coordinate. *)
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

Fixpoint code d xs : word :=
  match d with
  | 0 => []
  | S k => (0 <? nth k xs 0)::code k xs
  end.

Fixpoint weight (w:word) :=
  match w with [] => 0 | b::r => if b then S (weight r) else weight r end.

Fixpoint peak d :=
  match d with 0 => VLZero | S k => VLMax (peak k) (VLParam k) end.

Fixpoint bump d z :=
  match d with
  | 0 => z
  | S k => let y := bump k z in VLMax y (VLIMax (VLSucc y) (VLParam k))
  end.

Fixpoint gate d z :=
  match d with 0 => z | S k => VLIMax (gate k z) (VLParam k) end.

Fixpoint mark (w:word) z :=
  match w with
  | [] => VLSucc z
  | b::r => let y := mark r z in if b then VLIMax (VLSucc y) (VLParam (length r)) else y
  end.

Lemma code_length d xs : length (code d xs) = d.
Proof. induction d;cbn;auto. Qed.

Lemma sizes w : weight w <= length w /\
  (weight w = 0 -> w = repeat false (length w)) /\
  (weight w = length w -> w = repeat true (length w)).
Proof.
  induction w as [|[|] w [le [lo hi]]];cbn [weight length repeat];repeat split;try lia;auto.
  all: intro eq;f_equal;auto;lia.
Qed.

Lemma formed U d z : d <= U -> vlevel_wf U z ->
  vlevel_wf U (peak d) /\ vlevel_wf U (bump d z) /\ vlevel_wf U (gate d z).
Proof.
  induction d as [|d ih];intros le wf;[now repeat split|].
  destruct (ih ltac:(lia) wf) as [p [a b]].
  cbn [peak bump gate vlevel_wf]. repeat split;auto;lia.
Qed.

Lemma marked U w z : length w <= U -> vlevel_wf U z -> vlevel_wf U (mark w z).
Proof.
  induction w as [|[|] w ih];cbn [length mark vlevel_wf];intros le wf.
  - exact wf.
  - split;[apply ih;auto;lia|lia].
  - apply ih;auto;lia.
Qed.

Lemma grows d xs z : val xs (peak d) <= val xs z ->
  val xs (bump d z) = val xs z + weight (code d xs).
Proof.
  induction d as [|d ih];cbn [peak bump code weight vlevel_eval];intro le;[lia|].
  specialize (ih ltac:(lia)). unfold vlevel_imax_nat. destruct (nth d xs 0);cbn [Nat.ltb Nat.leb];lia.
Qed.

Lemma signal d xs z :
  (code d xs = repeat true d ->
    val xs z <= val xs (gate d z) /\ (0 < d -> 1 <= val xs (peak d))) /\
  (code d xs <> repeat true d -> val xs (gate d z) <= val xs (peak d)).
Proof.
  induction d as [|d [ih jh]];[cbn;intuition lia|].
  cbn [code gate peak repeat vlevel_eval]. unfold vlevel_imax_nat.
  destruct (nth d xs 0);cbn [Nat.ltb Nat.leb];split.
  - discriminate.
  - lia.
  - intro eq. injection eq as eq. specialize (ih eq). lia.
  - intro neq. specialize (jh ltac:(intro e;apply neq;now rewrite e)). lia.
Qed.

Lemma locate w xs z :
  val xs (peak (length w)) <= val xs z ->
  val xs (mark w z) <= S (val xs (bump (length w) z)) /\
  (val xs (bump (length w) z) < val xs (mark w z) <-> code (length w) xs = w).
Proof.
  induction w as [|b w ih];[cbn;intuition lia|].
  cbn [length peak mark bump code vlevel_eval]. intro le.
  destruct (ih ltac:(lia)) as [cap found].
  pose proof (@grows (length w) xs z ltac:(lia)).
  destruct b;cbn [vlevel_eval];unfold vlevel_imax_nat;destruct (nth (length w) xs 0);
    cbn [Nat.ltb Nat.leb];split;[lia|split|lia|split|lia|split|lia|split];try lia;try discriminate.
  all: try (intro eq;injection eq as eq;apply found in eq;lia).
  all: intro;f_equal;apply found;lia.
Qed.

Print Assumptions code_length.
Print Assumptions sizes.
Print Assumptions formed.
Print Assumptions marked.
Print Assumptions grows.
Print Assumptions signal.
Print Assumptions locate.
