(** Boundary cases for zero-face growth, axis tests and guarded escape. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.
From Joint Require Import ZeroFaceLive.
From Joint Require Import ZeroFaceTotal.

Definition x := VLParam 0.
Definition y := VLParam 1.
Definition gated := VLSucc (VLIMax x y).
Definition J : ranks := fun _ => y.
Definition K : width := fun _ => 1.
Definition rs : list entry := [(nameF,gated)].

Lemma good : valid J K rs.
Proof.
  split.
  - cbn. repeat constructor;cbn;intuition discriminate.
  - intros i v [eq|[]]. injection eq as <- <-. unfold J,K,gated,x,y. cbn. lia.
Qed.

(** No growth at input zero, and no escape along any axis. Yet the
    row first reaches one and then escapes by setting y to one. *)
Theorem delayed :
  seed J rs = 1 /\ fast J K rs = false /\ cleanb J K rs = false /\
  possible J K rs = false /\ collapsed (world J K rs).
Proof.
  do 4 (split;[reflexivity|]).
  apply (activation good).
  - apply (proj2 (numerical_iff good)),(proj2 (all_spec good)).
    intros [|b].
    + exists nameF,gated,[]. split;[now left|]. unfold leap. cbn. lia.
    + exists nameF,gated,[S (S b);1]. split;[now left|]. unfold leap. cbn. lia.
  - exists nameF,gated,[4;1]. split;[now left|]. unfold gap. cbn. lia.
Qed.

Theorem two_needed xs : gap y gated xs -> 0 < nth 0 xs 0 /\ 0 < nth 1 xs 0.
Proof.
  unfold gap,gated,x,y. cbn [depth vlevel_eval]. unfold vlevel_imax_nat.
  destruct (nth 1 xs 0);lia.
Qed.

(** A single axis does not witness every crossing at positive cuts.
    Also the set of valuations below a positive cut can fail to have
    a greatest element even after clipping. *)
Theorem positive :
  leap y (VLIMax x y) 1 [2;1] /\
  (forall i h, ~leap y (VLIMax x y) 1 (ray i h)) /\
  val [2;0] (VLIMax x y) <= 1 /\ val [0;1] (VLIMax x y) <= 1 /\
  1 < val [2;1] (VLIMax x y).
Proof.
  split;[unfold leap;cbn;lia|]. split;[|cbn;lia].
  intros i h. unfold leap,y,x. cbn [vlevel_eval]. rewrite !ray_at.
  unfold vlevel_imax_nat. destruct i as [|[|i]],h;cbn;lia.
Qed.

(** A visible occurrence can rescue a parameter hidden under imax.
    Successor output at the origin is also permitted. *)
Example visible :
  let v := VLMax gated x in
  clean 2 y v = true /\ exitb 2 y v = true /\ free 2 y v = true /\
  ~ safe_origin J [(nameF,v)] /\ collapsed (world J K [(nameF,v)]).
Proof.
  cbv zeta. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split.
  - intro h. apply (h nameF (VLMax gated x) (or_introl eq_refl)). unfold leap. cbn. lia.
  - apply shortcut;[|reflexivity]. split.
    + cbn. repeat constructor;cbn;intuition discriminate.
    + intros i v [eq|[]]. injection eq as <- <-. unfold J,K,gated,x,y. cbn. lia.
Qed.

Print Assumptions good.
Print Assumptions delayed.
Print Assumptions two_needed.
Print Assumptions positive.
Print Assumptions visible.
