(** The third selector equation defeats any bound on the multiplicity
    of universes for the same type. This concerns actual declarative
    typing, not just an interpretation or a raw reduction. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StratClosed StrengthClosed Spectrum RankTransfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation z := VLZero.
Local Abbreviation one := (VLSucc VLZero).
Local Abbreviation two := (VLSucc (VLSucc VLZero)).
Local Abbreviation prop := (VSort VLZero).

Definition mixed :=
  VApp (VLam (VSort one) strat_bottom) prop.

(** Both products have level two, but the codomains live in
    different universes. The domain has a canonical element. *)
Lemma third_products E U G :
  VEnvWF E -> at_number E 3 -> VCtxWF E U G ->
  VIsDefEq E U G (VForallE (VSort one) prop)
    (VForallE (VSort one) (VSort one)) (VSort two).
Proof.
  intros wf three wg.
  pose proof (VHasType_sort E U G one I) as a.
  pose proof (VHasType_forallE a (VHasType_sort E U (VSort one :: G) z I)) as l.
  pose proof (VHasType_forallE a (VHasType_sort E U (VSort one :: G) one I)) as r.
  apply (@numeric_erasure E 3 U wf three G (VSort two) _ _ wg
    (VHasType_sort E U G two I)).
  - exact (VDF_defeqDF (@VDF_sortDF E U G (VLIMax two one) two
      (conj I I) I (fun _ => eq_refl)) l).
  - exact (VDF_defeqDF (@VDF_sortDF E U G (VLIMax two two) two
      (conj I I) I (fun _ => eq_refl)) r).
Qed.

Theorem mixed_ranks E U G :
  VEnvWF E -> at_number E 3 -> VCtxWF E U G ->
  VHasType E U G mixed prop /\ VHasType E U G mixed (VSort one).
Proof.
  intros wf three wg.
  pose proof (VHasType_lam (VHasType_sort E U G one I)
    (strat_bottom_typed E U (VSort one :: G))) as f.
  pose proof (VHasType_sort E U G z I) as x.
  exact (conj (VHasType_app f x)
    (VHasType_app (VDF_defeqDF (third_products wf three wg) f) x)).
Qed.

Theorem third_not_unique E :
  VEnvWF E -> at_number E 3 -> ~ RankUnique E.
Proof.
  intros wf three uniq. destruct (@mixed_ranks E 0 [] wf three I) as [a b].
  discriminate (uniq 0 [] mixed z one I a b []).
Qed.

(** A large domain with a codomain which can change its level from
    zero to one lets imax switch the product's level from zero to
    the full level of the domain. *)
Definition switch u := VForallE (VSort u) mixed.

Theorem switch_ranks E U G u :
  VEnvWF E -> at_number E 3 -> VCtxWF E U G -> vlevel_wf U u ->
  VHasType E U G (switch u) prop /\
  VHasType E U G (switch u) (VSort (VLSucc u)).
Proof.
  intros wf three wg wu. pose proof (VHasType_sort E U G u wu) as a.
  destruct (mixed_ranks wf three (strat_cons wg a)) as [lo hi].
  split.
  - exact (VDF_defeqDF (@VDF_sortDF E U G (VLIMax (VLSucc u) z) z
      (conj wu I) I (fun _ => eq_refl)) (VHasType_forallE a lo)).
  - refine (VDF_defeqDF (@VDF_sortDF E U G (VLIMax (VLSucc u) one)
      (VLSucc u) (conj wu I) wu _) (VHasType_forallE a hi)).
    intro ls. cbn. lia.
Qed.

Fixpoint multiplexer (us : list VLevel) : VExpr :=
  match us with
  | [] => mixed
  | u::vs => VForallE (switch u) (multiplexer vs)
  end.

Theorem simultaneous E U G us :
  VEnvWF E -> at_number E 3 -> VCtxWF E U G -> Forall (vlevel_wf U) us ->
  VHasType E U G (multiplexer us) prop /\
  VHasType E U G (multiplexer us) (VSort one) /\
  forall u, In u us -> VHasType E U G (multiplexer us) (VSort (VLSucc u)).
Proof.
  intros wf three wg w. revert G wg.
  induction w as [|u vs wu w ih]; intros G wg.
  - destruct (mixed_ranks wf three wg). repeat split; auto; contradiction.
  - destruct (@switch_ranks E U G u wf three wg wu) as [lo hi].
    destruct (ih _ (strat_cons wg lo)) as [base [small rest]].
    cbn [multiplexer]. split.
    + exact (VDF_defeqDF (@VDF_sortDF E U G (VLIMax z z) z
        (conj I I) I (fun _ => eq_refl)) (VHasType_forallE lo base)).
    + split.
      * exact (VDF_defeqDF (@VDF_sortDF E U G (VLIMax z one) one
          (conj I I) I (fun _ => eq_refl)) (VHasType_forallE lo small)).
      * intros v [<-|vin].
        -- refine (VDF_defeqDF (@VDF_sortDF E U G (VLIMax (VLSucc u) one)
             (VLSucc u) (conj wu I) wu _) (VHasType_forallE hi small)).
           intro ls. cbn. lia.
        -- pose proof (proj1 (Forall_forall _ _) w v vin) as wv.
           exact (VDF_defeqDF (@VDF_sortDF E U G (VLIMax z (VLSucc v)) (VLSucc v)
             (conj I wv) wv (fun _ => eq_refl)) (VHasType_forallE lo (rest v vin))).
Qed.

Print Assumptions third_products.
Print Assumptions mixed_ranks.
Print Assumptions third_not_unique.
Print Assumptions switch_ranks.
Print Assumptions simultaneous.

(** For ranks strictly below a selector cutoff n >= 3, even terms
    with different types can be compared at either type. Only two
    conversions are needed, with a common intermediate type at rank
    zero and the chosen rank. *)
Lemma below_bottom E U G n i A :
  VEnvWF E -> at_number E n -> 3 <= n -> i < n -> VCtxWF E U G ->
  VHasType E U G A (VSort (strat_numeral i)) ->
  cast_path E U G A strat_bottom.
Proof.
  intros wf h le lt wg ty.
  pose proof (@numeric_erasure E 1 U wf (@downward E n 1 wf ltac:(lia) h)
    G prop) as low.
  destruct i as [|i].
  - exact (cast_edge (low _ _ wg (VHasType_sort E U G z I) ty (strat_bottom_typed E U G))).
  - pose proof (@vlevel_wf_mono 0 U _ (Nat.le_0_l U) (strat_numeral_wf i)) as wi.
    destruct (@switch_ranks E U G _ wf (@downward E n 3 wf le h) wg wi) as [p q].
    exact (cast_join (cast_edge (@numeric_erasure E (S (S i)) U wf
      (@downward E n (S (S i)) wf lt h) G _ _ _ wg
      (VHasType_sort E U G (strat_numeral (S i)) wi) ty q))
      (cast_edge (low _ _ wg (VHasType_sort E U G z I) p (strat_bottom_typed E U G)))).
Qed.

Theorem below_exact E U G n i A x y :
  VEnvWF E -> at_number E n -> 3 <= n -> i < n -> VCtxWF E U G ->
  VHasType E U G A (VSort (strat_numeral i)) ->
  (VIsDefEq E U G x y A <->
     VHasType E U G x strat_bottom /\ VHasType E U G y strat_bottom).
Proof.
  intros wf h le lt wg a. pose proof (below_bottom wf h le lt wg a) as path.
  split.
  - intro eq. pose proof (cast_apply path eq) as b.
    exact (conj (VIsDefEq_refl_l b) (VIsDefEq_refl_r b)).
  - intros [b c]. exact (cast_apply (cast_reverse path)
      (VDF_proofIrrel (strat_bottom_typed E U G) b c)).
Qed.

Theorem below_prop E U G n i :
  VEnvWF E -> at_number E n -> S (S (S i)) <= n -> VCtxWF E U G ->
  VHasType E U G (VSort (strat_numeral i)) prop.
Proof.
  intros wf h le wg.
  pose proof (@vlevel_wf_mono 0 U _ (Nat.le_0_l U) (strat_numeral_wf i)) as wi.
  pose proof (@below_bottom E U G n (S (S i)) _ wf h ltac:(lia) le wg
    (VHasType_sort E U G (strat_numeral (S i)) wi)) as from.
  pose proof (@below_bottom E U G n 1 prop wf h ltac:(lia) ltac:(lia) wg
    (VHasType_sort E U G z I)) as to.
  exact (cast_apply (cast_reverse to)
    (cast_apply from (VHasType_sort E U G (strat_numeral i) wi))).
Qed.

Corollary prop_self E U G :
  VEnvWF E -> at_number E 3 -> VCtxWF E U G -> VHasType E U G prop prop.
Proof. intros wf h wg. exact (@below_prop E U G 3 0 wf h (le_n 3) wg). Qed.

Print Assumptions below_bottom.
Print Assumptions below_exact.
Print Assumptions below_prop.
Print Assumptions prop_self.
