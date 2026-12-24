(** A sharp family at every positive output depth H. Each of the H
    constant steps is the only way across its cut. A successor activated
    at H is the only way across H itself. A parameter activated at H+1
    is the only possible escape. All recursors are unary. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import Syntax SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded StratClosed LimitDecl MultiDecl FlexDecl
  SharedDecl SharedLevel SharedSearch SharedSpectrum SharedContext.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition unary : width := fun _ => 0.
Definition stepName i := NameNum nameB (N.of_nat i).
Definition runName := NameNum nameL 0%N.
Definition endName := NameNum nameR 0%N.
Definition rung i : entry := (stepName i, strat_numeral (S i)).
Definition run : entry := (runName, VLSucc a).
Definition last : entry := (endName, a).
Definition ladder h := run :: last :: map rung (seq 0 h).
Definition index h : ranks := fun n =>
  match n with
  | NameNum p i =>
    if name_eqb p nameB then strat_numeral (N.to_nat i)
    else if name_eqb p nameL then VLMax a (strat_numeral h)
    else strat_numeral (S h)
  | _ => VLZero
  end.

Lemma step_index h i : index h (stepName i) = strat_numeral i.
Proof. change (strat_numeral (N.to_nat (N.of_nat i)) = strat_numeral i). now rewrite Nat2N.id. Qed.

Lemma nat_wf i : vlevel_wf 1 (strat_numeral i).
Proof. exact (vlevel_wf_mono _ (Nat.le_0_l 1) (strat_numeral_wf i)). Qed.

Lemma nat_depth i : depth (strat_numeral i) = i.
Proof. induction i; cbn; congruence. Qed.

Lemma size h : length (ladder h) = h+2.
Proof. unfold ladder. cbn [length]. rewrite length_map,length_seq. lia. Qed.

Lemma named xs : NoDup xs -> NoDup (map stepName xs).
Proof.
  induction 1 as [|i xs no _ ih]; cbn; constructor; [|exact ih].
  intro p. apply in_map_iff in p. destruct p as [j [e m]]. unfold stepName in e.
  injection e as e. apply Nat2N.inj in e. congruence.
Qed.

Lemma distinct h : NoDup (nameB :: nameL :: nameR :: map fst (ladder h)).
Proof.
  unfold ladder. cbn [map run last fst]. rewrite map_map.
  change (NoDup (nameB::nameL::nameR::runName::endName::map stepName (seq 0 h))).
  repeat first [apply NoDup_cons | apply named, seq_NoDup].
  all: cbn [In]; intros p; repeat destruct p as [p|p]; try discriminate;
    apply in_map_iff in p; destruct p as [i [e _]]; discriminate.
Qed.

Lemma good h : valid (index h) unary (ladder h).
Proof.
  split; [apply distinct|]. intros n v [e|[e|m]].
  - injection e as <- <-. exact (conj (conj (le_n 1) (nat_wf h)) (le_n 1)).
  - injection e as <- <-. exact (conj (nat_wf (S h)) (le_n 1)).
  - apply in_map_iff in m. destruct m as [i [e m]]. injection e as <- <-.
    rewrite step_index. exact (conj (nat_wf i) (nat_wf (S i))).
Qed.

Lemma output_depth xs : limit (map rung xs) = list_max (map S xs).
Proof.
  induction xs as [|i xs ih]; [reflexivity|].
  change (Nat.max (depth (strat_numeral (S i))) (limit (map rung xs)) =
    Nat.max (S i) (list_max (map S xs))). now rewrite nat_depth,ih.
Qed.

Theorem height h : 0 < h -> limit (ladder h) = h.
Proof.
  intro pos. change (Nat.max 1 (Nat.max 0 (limit (map rung (seq 0 h)))) = h).
  rewrite output_depth. set (xs := map S (seq 0 h)).
  assert (upper : list_max xs <= h).
  { apply list_max_le,Forall_forall. intros k t. apply in_map_iff in t.
    destruct t as [i [<- q]]. apply in_seq in q. lia. }
  pose proof (proj1 (list_max_le xs _) (le_n _)) as le.
  assert (m : In h xs).
  { apply in_map_iff. exists (h-1). split; [lia|apply in_seq;lia]. }
  rewrite Forall_forall in le. specialize (le _ m). lia.
Qed.

Lemma passes h b : crosses (index h) (ladder h) b.
Proof.
  destruct (lt_dec b h).
  - exists (stepName b),(strat_numeral (S b)),[]. split.
    + right;right. apply in_map_iff. exists b. split; [reflexivity|apply in_seq;lia].
    + unfold leap. rewrite step_index,!strat_numeral_eval. lia.
  - exists runName,(VLSucc a),[b]. split; [now left|].
    change (Nat.max b (vlevel_eval [b] (strat_numeral h)) <= b /\ b < S b).
    rewrite strat_numeral_eval. lia.
Qed.

Theorem full h : collapsed (world (index h) unary (ladder h)).
Proof.
  apply (total (good h)). split; [apply passes|].
  exists endName,a,[S (S h)]. split; [now right;left|].
  change (vlevel_eval [S (S h)] (strat_numeral (S h)) + 0 < S (S h)).
  rewrite strat_numeral_eval. lia.
Qed.

Section Minimal.
Context {h:nat} {ss:list entry} (sub:incl ss (ladder h)).

Lemma across b : b <= h -> crosses (index h) ss b ->
  In (if b <? h then rung b else run) ss.
Proof.
  intros le [n [v [xs [m p]]]]. pose proof (sub m) as all.
  destruct all as [e|[e|r]].
  - injection e as <- <-.
    change (Nat.max (vlevel_eval xs a) (vlevel_eval xs (strat_numeral h)) <= b /\
      b < S (vlevel_eval xs a)) in p. rewrite strat_numeral_eval in p.
    destruct (Nat.ltb_spec b h); [lia|exact m].
  - injection e as <- <-.
    change (vlevel_eval xs (strat_numeral (S h)) <= b /\ b < vlevel_eval xs a) in p.
    rewrite strat_numeral_eval in p. lia.
  - apply in_map_iff in r. destruct r as [i [e t]]. apply in_seq in t. injection e as <- <-.
    unfold leap in p. cbn [depth vlevel_eval] in p. rewrite step_index,!strat_numeral_eval in p.
    destruct (Nat.ltb_spec b h); [replace b with i by lia;exact m|lia].
Qed.

Lemma final : escapes (index h) ss -> In last ss.
Proof.
  intros [n [v [xs [m p]]]]. pose proof (sub m) as all.
  destruct all as [e|[e|r]].
  - injection e as <- <-.
    change (Nat.max (vlevel_eval xs a) (vlevel_eval xs (strat_numeral h)) + 1 <
      S (vlevel_eval xs a)) in p. lia.
  - now rewrite e.
  - apply in_map_iff in r. destruct r as [i [e t]]. injection e as <- <-.
    unfold gap in p. cbn [depth vlevel_eval] in p. rewrite step_index,!strat_numeral_eval,nat_depth in p. lia.
Qed.

Theorem indispensable : valid (index h) unary ss ->
  collapsed (world (index h) unary ss) -> incl (ladder h) ss.
Proof.
  intros ok all. apply (total ok) in all as [c g].
  intros t [<-|[<-|m]].
  - pose proof (across (le_n h) (c h)) as e. now rewrite Nat.ltb_irrefl in e.
  - exact (final g).
  - apply in_map_iff in m. destruct m as [i [<- r]]. apply in_seq in r.
    pose proof (@across i ltac:(lia) (c i)) as p.
    destruct (Nat.ltb_spec i h); [exact p|lia].
Qed.

Theorem lower_bound : valid (index h) unary ss ->
  collapsed (world (index h) unary ss) -> h+2 <= length ss.
Proof.
  intros ok c. pose proof (distinct h) as nd. rewrite !NoDup_cons_iff in nd.
  rewrite <- size. apply NoDup_incl_length; [apply (NoDup_map_inv fst); tauto|].
  exact (indispensable ok c).
Qed.
End Minimal.

Corollary no_constant_bound k :
  exists J rs, valid J unary rs /\ collapsed (world J unary rs) /\
    forall ss, incl ss rs -> valid J unary ss -> length ss <= k ->
      ~ collapsed (world J unary ss).
Proof.
  exists (index k),(ladder k). split; [apply good|]. split; [apply full|].
  intros ss sub ok len c. pose proof (lower_bound sub ok c). lia.
Qed.

Print Assumptions step_index.
Print Assumptions nat_wf.
Print Assumptions nat_depth.
Print Assumptions size.
Print Assumptions named.
Print Assumptions distinct.
Print Assumptions good.
Print Assumptions output_depth.
Print Assumptions height.
Print Assumptions passes.
Print Assumptions full.
Print Assumptions across.
Print Assumptions final.
Print Assumptions indispensable.
Print Assumptions lower_bound.
Print Assumptions no_constant_bound.
