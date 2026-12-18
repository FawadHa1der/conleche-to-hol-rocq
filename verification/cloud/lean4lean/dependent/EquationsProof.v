(** Executable proof recognition on well-typed inputs.
    The fuel bounds the largest individual weak-head search. Inference
    itself is structurally recursive. As in VInferType, it assumes the
    input is typed and does not check each argument again. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas PatternConfluence.
From Joint Require Import NestRun StratDecLevel StratUnique.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint inferTypeRun (fuel : nat) (G : list VExpr) (x : VExpr) : option VExpr :=
  match x with
  | VBVar i => vlookup_fn G i
  | VSort u => Some (VSort (VLSucc u))
  | VConst _ _ => None
  | VLam A b =>
    match inferTypeRun fuel (A :: G) b with
    | Some B => Some (VForallE A B)
    | None => None
    end
  | VApp f a =>
    match inferTypeRun fuel G f with
    | Some F =>
      match headRun fuel F with
      | Some (VForallE _ B) => Some (vinst0 B a)
      | _ => None
      end
    | None => None
    end
  | VForallE A B =>
    match inferTypeRun fuel G A, inferTypeRun fuel (A :: G) B with
    | Some X, Some Y =>
      match headRun fuel X, headRun fuel Y with
      | Some (VSort u), Some (VSort v) => Some (VSort (VLIMax u v))
      | _, _ => None
      end
    | _, _ => None
    end
  end.

Lemma lookup_run {G i A} : VLookup G i A -> vlookup_fn G i = Some A.
Proof.
  unfold vlookup_fn. induction 1; [reflexivity|]. cbn [nth_error].
  destruct (nth_error G i); [|discriminate].
  injection IHVLookup as <-. unfold vlift. rewrite vliftN_comp. reflexivity.
Qed.

Theorem inferTypeRun_mono {n m G x A} :
  inferTypeRun n G x = Some A -> n <= m -> inferTypeRun m G x = Some A.
Proof.
  revert G A. induction x as [i|u|c us|f IHf a IHa|T IHT b IHb|T IHT b IHb];
    intros G A h le; cbn [inferTypeRun] in *; try exact h.
  - destruct (inferTypeRun n G f) as [F|] eqn:tf; [|discriminate].
    destruct (headRun n F) as [z|] eqn:rf; [|discriminate].
    rewrite (IHf _ _ tf le), (headRun_mono rf le). exact h.
  - destruct (inferTypeRun n (T :: G) b) as [B|] eqn:tb; [|discriminate].
    rewrite (IHb _ _ tb le). exact h.
  - destruct (inferTypeRun n G T) as [X|] eqn:tx; [|discriminate].
    destruct (inferTypeRun n (T :: G) b) as [Y|] eqn:ty; [|discriminate].
    destruct (headRun n X) as [z|] eqn:rx; [|discriminate].
    destruct (headRun n Y) as [w|] eqn:ry; [|destruct z; discriminate].
    rewrite (IHT _ _ tx le), (IHb _ _ ty le), (headRun_mono rx le),
      (headRun_mono ry le). exact h.
Qed.

Theorem inferTypeRun_complete {U G x A} :
  VInferType venv_empty U vpat_empty G x A ->
  exists k, forall n, k <= n -> inferTypeRun n G x = Some A.
Proof.
  intro h. induction h as
    [G i A lk|G u wu|G c ci ls hc|G f F A B a tf ih r ta|
     G A u b B ta tb ih|G A X u B Y v tx ia rx ty ib ry].
  - exists 0. intros. exact (lookup_run lk).
  - exists 0. reflexivity.
  - discriminate hc.
  - destruct ih as [i hi]. destruct (headRun_complete r
      (@VWHNF_forallE venv_empty U vpat_empty G A B)) as [j hj].
    exists (Nat.max i j). intros n hn. cbn [inferTypeRun].
    now rewrite (hi n ltac:(lia)), (hj n ltac:(lia)).
  - destruct ih as [i hi]. exists i. intros n hn. cbn [inferTypeRun].
    now rewrite (hi n hn).
  - destruct ia as [i hi]. destruct ib as [j hj].
    destruct (headRun_complete rx (@VWHNF_sort venv_empty U vpat_empty G u))
      as [k hk].
    destruct (headRun_complete ry (@VWHNF_sort venv_empty U vpat_empty (A :: G) v))
      as [l hl].
    exists (Nat.max (Nat.max i j) (Nat.max k l)). intros n hn. cbn [inferTypeRun].
    now rewrite (hi n ltac:(lia)), (hj n ltac:(lia)), (hk n ltac:(lia)), (hl n ltac:(lia)).
Qed.

Definition isProof (fuel : nat) (G : list VExpr) (x : VExpr) : option bool :=
  match inferTypeRun fuel G x with
  | Some A =>
    match inferTypeRun fuel G A with
    | Some T =>
      match headRun fuel T with
      | Some (VSort u) => Some (strat_levelb u VLZero)
      | _ => None
      end
    | None => None
    end
  | None => None
  end.

Theorem isProof_mono {n m G x b} :
  isProof n G x = Some b -> n <= m -> isProof m G x = Some b.
Proof.
  unfold isProof. intros h le.
  destruct (inferTypeRun n G x) as [A|] eqn:ea; [|discriminate].
  destruct (inferTypeRun n G A) as [T|] eqn:et; [|discriminate].
  destruct (headRun n T) as [z|] eqn:ez; [|discriminate].
  rewrite (inferTypeRun_mono ea le), (inferTypeRun_mono et le), (headRun_mono ez le).
  exact h.
Qed.

Lemma strat_levelb_zero {u v} :
  vlevel_equiv u v -> strat_levelb u VLZero = strat_levelb v VLZero.
Proof.
  intro h. destruct (strat_levelb u VLZero) eqn:u0.
  - symmetry. apply strat_levelb_iff. eapply vlevel_equiv_trans;
      [exact (vlevel_equiv_symm h)|now apply strat_levelb_iff].
  - destruct (strat_levelb v VLZero) eqn:v0; [|reflexivity].
    pose proof (vlevel_equiv_trans h (proj1 (strat_levelb_iff v VLZero) v0)) as z.
    rewrite (proj2 (strat_levelb_iff u VLZero) z) in u0. discriminate.
Qed.

Theorem isProof_complete {U G x A u} :
  DefEqInjectivity venv_empty -> VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A -> VHasType venv_empty U G A (VSort u) ->
  exists k, forall n, k <= n -> isProof n G x = Some (strat_levelb u VLZero).
Proof.
  intros inj wg tx ta. pose proof (PatternParamsFor_empty inj) as pp.
  destruct (VInferType_exists pp wg tx) as [B tb].
  destruct (VIsDefEq_uniq_same VEnvWF_empty inj wg tx (VInferType_hasType pp wg tb))
    as [w ab].
  pose proof (VIsDefEq_refl_r (strat_empty_sort_retype wg ta ab)) as bu.
  destruct (VInferType_exists pp wg bu) as [Y ty].
  destruct (VIsDefEq_uniq_same VEnvWF_empty inj wg (VInferType_hasType pp wg ty) bu)
    as [l eq].
  destruct (VIsDefEq_reduce_sort pp wg eq) as [v [r ev]].
  destruct (inferTypeRun_complete tb) as [i hi].
  destruct (inferTypeRun_complete ty) as [j hj].
  destruct (headRun_complete r (@VWHNF_sort venv_empty U vpat_empty G v)) as [k hk].
  exists (Nat.max i (Nat.max j k)). intros n hn. unfold isProof.
  now rewrite (hi n ltac:(lia)), (hj n ltac:(lia)), (hk n ltac:(lia)), (strat_levelb_zero ev).
Qed.

Theorem isProof_sound {U G x A u n b} :
  DefEqInjectivity venv_empty -> VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A -> VHasType venv_empty U G A (VSort u) ->
  isProof n G x = Some b -> b = strat_levelb u VLZero.
Proof.
  intros inj wg tx ta h. destruct (isProof_complete inj wg tx ta) as [k hk].
  pose proof (isProof_mono h (Nat.le_max_l n k)) as H.
  rewrite (hk _ (Nat.le_max_r n k)) in H. congruence.
Qed.
Print Assumptions inferTypeRun_complete.
Print Assumptions isProof_mono.
Print Assumptions isProof_complete.
Print Assumptions isProof_sound.
