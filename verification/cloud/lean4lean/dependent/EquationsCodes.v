(** Pointed codes for a non-vacuous semantics of open contexts.
    The point is part of the code, never obtained by choosing a section
    of an arbitrary family. Even a context assuming False can be tested.
    This is a model for separation, not a consistency interpretation. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory.
From Joint Require Import ProductBoundary.
Set Implicit Arguments.

Section Codes.
Context {V : Type} `{ST : SetTheory V}.

(** The graph stores a tag, a carrier X and the singleton {p} of the
    distinguished point. The singleton lives in the same universe as X
    by separation, without any transitivity axiom on [univ]. *)
Definition pointCode (t X p : V) : V :=
  graph (fun k => iteV (k = empty) t
              (iteV (k = unitSet) X (upair p p))) (univ 1).
Definition codeTag (a : V) := app a empty.
Definition decode (a : V) := app a unitSet.
Definition chosen (a : V) := sUnion (app a (univ 0)).

Lemma univ_not_empty n : univ n <> empty.
Proof.
  intro E. pose proof (empty_mem_univ n) as H.
  rewrite E in H. exact (not_mem_empty H).
Qed.

Lemma univ_not_unit n : univ n <> unitSet.
Proof.
  intro E. pose proof (empty_mem_univ n) as H.
  rewrite E, mem_unitSet_iff in H. apply pt_ne_empty. now symmetry.
Qed.

Lemma tag_code (t X p : V) : codeTag (pointCode t X p) = t.
Proof.
  unfold codeTag, pointCode. rewrite (app_graph (empty_mem_univ 1)).
  apply iteV_true. reflexivity.
Qed.

Lemma decode_code (t X p : V) : decode (pointCode t X p) = X.
Proof.
  assert (H : unitSet ∈ˢ univ 1).
  { apply (univ_mono (m := 0)); [lia|apply unitSet_mem_univ_zero]. }
  unfold decode, pointCode. rewrite (app_graph H).
  rewrite (iteV_false _ _ unitSet_ne_empty). apply iteV_true. reflexivity.
Qed.

Lemma chosen_code (t X p : V) : chosen (pointCode t X p) = p.
Proof.
  unfold chosen, pointCode. rewrite (app_graph (univ_mem_succ 0)).
  rewrite (iteV_false _ _ (univ_not_empty 0)), (iteV_false _ _ (univ_not_unit 0)).
  apply ext. intro z. rewrite mem_sUnion. split.
  - intros [w [Hw Hz]]. apply mem_upair in Hw.
    destruct Hw as [-> | ->]; exact Hz.
  - intro Hz. exists p. split; [apply mem_upair; auto|exact Hz].
Qed.

Definition pointedUniverse (n : nat) : V :=
  sep (piSet (univ 1) (fun _ => univ (S n)))
      (fun a => IsTy (decode a) /\ chosen a ∈ˢ decode a /\
                (n = 0 -> decode a ∈ˢ univ 0)).

Lemma code_in {t X p : V} {n : nat} :
  t ∈ˢ univ (S n) -> X ∈ˢ univ (S n) ->
  IsTy X -> p ∈ˢ X -> (n = 0 -> X ∈ˢ univ 0) ->
  pointCode t X p ∈ˢ pointedUniverse n.
Proof.
  intros Ht HX HI Hp H0. unfold pointedUniverse. apply mem_sep. split.
  - unfold pointCode. apply graph_mem_piSet. intros k _.
    destruct (classic_em (k = empty)) as [He|He].
    + rewrite (iteV_true _ _ He). exact Ht.
    + rewrite (iteV_false _ _ He).
      destruct (classic_em (k = unitSet)) as [Hu|Hu].
      * rewrite (iteV_true _ _ Hu). exact HX.
      * rewrite (iteV_false _ _ Hu).
        replace (upair p p) with (sep X (fun x => x = p)).
        -- apply sep_mem_univ. exact HX.
        -- apply ext. intro z. rewrite mem_upair, mem_sep.
           split; [tauto|]. intros [-> | ->]; auto.
  - rewrite chosen_code, decode_code. auto.
Qed.

Lemma in_pointed {a : V} {n : nat} : a ∈ˢ pointedUniverse n ->
  decode a ∈ˢ typeU (S n) /\ chosen a ∈ˢ decode a /\
  (n = 0 -> decode a ∈ˢ univ 0).
Proof.
  unfold pointedUniverse. rewrite mem_sep.
  intros [Hg [HI [Hp H0]]]. split; [|auto].
  apply mem_typeU_pos; [lia|]. split; [|exact HI].
  assert (H : unitSet ∈ˢ univ 1).
  { apply (univ_mono (m := 0)); [lia|apply unitSet_mem_univ_zero]. }
  exact (app_mem_piSet Hg H).
Qed.

Definition truthCode : V := pointCode empty unitSet pt.
Definition sortCode (n : nat) : V :=
  pointCode (univ n) (pointedUniverse n) truthCode.

Lemma truth_in n : truthCode ∈ˢ pointedUniverse n.
Proof.
  apply code_in.
  - apply empty_mem_univ.
  - apply (univ_mono (m := 0)); [lia|apply unitSet_mem_univ_zero].
  - left. apply unitSet_mem_univ_zero.
  - apply pt_mem_unitSet.
  - intros _. apply unitSet_mem_univ_zero.
Qed.

Lemma sort_in n : sortCode n ∈ˢ pointedUniverse (S n).
Proof.
  apply code_in.
  - apply (univ_mono (m := S n)); [lia|apply univ_mem_succ].
  - apply sep_mem_univ. apply piSet_mem_univ; [lia| |].
    + apply (univ_mono (m := 2)); [lia|apply univ_mem_succ].
    + intros x _. apply univ_mem_succ.
  - right. split.
    + intro E. pose proof (truth_in n) as H. rewrite E in H.
      exact (graph_not_mem_pt H).
    + intro H. unfold pointedUniverse in H. apply mem_sep in H.
      exact (proj2 (strict_piSet _ _) (proj1 H)).
  - apply truth_in.
  - discriminate.
Qed.

Lemma sortCode_injective (n m : nat) : sortCode n = sortCode m -> n = m.
Proof.
  intro E. apply (f_equal codeTag) in E. unfold sortCode in E.
  rewrite !tag_code in E. destruct (Nat.lt_trichotomy n m) as [H|[H|H]].
  - exfalso. apply (irreflexive_mem (univ m)). rewrite <- E at 1.
    apply (univ_mono (m := S n)); [lia|apply univ_mem_succ].
  - exact H.
  - exfalso. apply (irreflexive_mem (univ n)). rewrite E at 1.
    apply (univ_mono (m := S m)); [lia|apply univ_mem_succ].
Qed.

(** A product carries one observer bit in addition to its extension.
    Its cost is independent of the universe of its domain. In particular
    the tag survives the impredicative product rule. *)
Variable observe : V -> V -> Prop.
Definition piCode (a : V) (b : V -> V) : V :=
  pointCode (iteV (observe a (graph b (decode a))) unitSet empty)
    (piV (decode a) (fun x => decode (b x)))
    (lamV (decode a) (fun x => chosen (b x))).

Lemma piCode_congr {a : V} {b b' : V -> V} :
  (forall x, x ∈ˢ decode a -> b x = b' x) -> piCode a b = piCode a b'.
Proof.
  intro H. unfold piCode. rewrite (graph_congr H).
  f_equal.
  - apply piV_congr. intros x Hx. now rewrite (H x Hx).
  - apply lamV_congr. intros x Hx. now rewrite (H x Hx).
Qed.

Lemma sortCode_ne_piCode n a b : sortCode n <> piCode a b.
Proof.
  intro E. apply (f_equal codeTag) in E. unfold sortCode, piCode in E.
  rewrite !tag_code in E.
  destruct (classic_em (observe a (graph b (decode a)))) as [H|H].
  - rewrite (iteV_true _ _ H) in E. exact (univ_not_unit n E).
  - rewrite (iteV_false _ _ H) in E. exact (univ_not_empty n E).
Qed.

Lemma piCode_observe {a a' b b'} : piCode a b = piCode a' b' ->
  (observe a (graph b (decode a)) <-> observe a' (graph b' (decode a'))).
Proof.
  intro E. apply (f_equal codeTag) in E. unfold piCode in E.
  rewrite !tag_code in E.
  split; intro H;
    match goal with |- ?P => destruct (classic_em P) as [H'|H']; [exact H'|] end;
    rewrite (iteV_true _ _ H), (iteV_false _ _ H') in E;
    exfalso; apply unitSet_ne_empty; auto.
Qed.

Lemma piCode_in {u v : nat} {a : V} {b : V -> V} :
  a ∈ˢ pointedUniverse u ->
  (forall x, x ∈ˢ decode a -> b x ∈ˢ pointedUniverse v) ->
  piCode a b ∈ˢ pointedUniverse (imaxNat u v).
Proof.
  intros HA HB. pose proof (proj1 (in_pointed HA)) as HA'.
  assert (HB' : forall x, x ∈ˢ decode a -> decode (b x) ∈ˢ typeU (S v)).
  { intros x Hx. exact (proj1 (in_pointed (HB x Hx))). }
  assert (H0 : v = 0 ->
    piV (decode a) (fun x => decode (b x)) ∈ˢ univ 0).
  { intro Hv. assert (Hp : isPropFibres (decode a) (fun x => decode (b x))).
    { intros x Hx. exact (proj2 (proj2 (in_pointed (HB x Hx))) Hv). }
    rewrite (piV_true Hp). apply truthVal_mem_univ_zero. }
  apply code_in.
  - destruct (classic_em (observe a (graph b (decode a)))) as [H|H].
    + rewrite (iteV_true _ _ H). apply (univ_mono (m := 0));
        [lia|apply unitSet_mem_univ_zero].
    + rewrite (iteV_false _ _ H). apply empty_mem_univ.
  - destruct v as [|v].
    + apply (univ_mono (m := 0)); [lia|]. apply H0. reflexivity.
    + exact (mem_univ_of_mem_typeU (piV_mem_typeU HA' HB')).
  - apply IsTy_piV.
  - apply lamV_mem.
    + intros x Hx. exact (proj1 (proj2 (in_pointed (HB x Hx)))).
    + intros x Hx. exact (IsTy_of_mem_typeU (HB' x Hx)).
  - destruct v; [exact H0|]. unfold imaxNat. lia.
Qed.
End Codes.

Print Assumptions piCode_in.
Print Assumptions sort_in.
Print Assumptions sortCode_injective.
Print Assumptions sortCode_ne_piCode.
Print Assumptions piCode_observe.
