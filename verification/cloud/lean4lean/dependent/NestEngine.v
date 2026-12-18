(** The pointed model of EquationsCodes admits tags with values in
    typeU 1, even for products landing in Prop. This specialization
    keeps its entire decoded semantics. We use variable, sort, and
    binary branching product tags. A complete derivation is interpreted
    under ONE choice of these semantic operations. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes NestCodes TaggedTree.
Import ListNotations.
Set Implicit Arguments.

Section Labels.
Context {V : Type} `{ST : SetTheory V}.

Definition small (v : V) := v ∈ˢ typeU 1 /\ v <> empty.
Definition read (c : V) := iteV (small (codeTag c)) (codeTag c) unitSet.

Lemma read_small c : small (read c).
Proof.
  unfold read. destruct (classic_em (small (codeTag c))) as [h|h].
  - now rewrite (iteV_true _ _ h).
  - rewrite (iteV_false _ _ h). exact (conj unit_small unitSet_ne_empty).
Qed.

Lemma read_code t X p : small t -> read (pointCode t X p) = t.
Proof.
  intro h. unfold read. rewrite tag_code. now apply iteV_true.
Qed.

Lemma pack_ok t : small (pack t).
Proof. exact (conj (pack_small t) (pack_live t)). Qed.

Lemma wrap_ok a b : small a -> small b -> small (wrap a b).
Proof.
  intros [ha ha'] [hb _]. split.
  - exact (wrap_small _ _ ha hb).
  - exact (proj1 (wrap_live ha')).
Qed.

Definition relabel (t c : V) := pointCode t (decode c) (chosen c).

Lemma relabel_in n t c :
  small t -> c ∈ˢ pointedUniverse n -> relabel t c ∈ˢ pointedUniverse n.
Proof.
  intros [hs _] hc. destruct (in_pointed hc) as [ht [hp hz]].
  apply code_in.
  - apply (univ_mono (m := 1)); [lia | exact (mem_univ_of_mem_typeU hs)].
  - exact (mem_univ_of_mem_typeU ht).
  - exact (IsTy_of_mem_typeU ht).
  - exact hp.
  - exact hz.
Qed.

Definition sortLabel n := P (num 0) (num n).
Definition bitLabel (b : bool) := P (num 1) (if b then num 1 else num 0).
Definition piLabel a b c := P (num 2) (P a (P b c)).

Definition token (b : bool) := pointCode (pack (bitLabel b)) unitSet pt.

Lemma token_in b n : token b ∈ˢ pointedUniverse n.
Proof.
  apply code_in.
  - apply (univ_mono (m := 1)); [lia|]. exact (mem_univ_of_mem_typeU (pack_small _)).
  - apply (univ_mono (m := 0)); [lia|exact unitSet_mem_univ_zero].
  - left. exact unitSet_mem_univ_zero.
  - exact pt_mem_unitSet.
  - intros _. exact unitSet_mem_univ_zero.
Qed.

Definition select (a : V) (b : bool) :=
  iteV (token b ∈ˢ decode a) (token b) (chosen a).

Lemma select_in a n b : a ∈ˢ pointedUniverse n -> select a b ∈ˢ decode a.
Proof.
  intro ha. unfold select. destruct (classic_em (token b ∈ˢ decode a)) as [h|h].
  - now rewrite (iteV_true _ _ h).
  - rewrite (iteV_false _ _ h). exact (proj1 (proj2 (in_pointed ha))).
Qed.

Definition pSort n := relabel (pack (sortLabel n)) (sortCode n).
Definition pTag (a g : V) :=
  wrap (pack (num 2))
    (wrap (read a)
      (wrap (read (app g (select a false))) (read (app g (select a true))))).
Definition pPi (a : V) (b : V -> V) :=
  relabel (pTag a (graph b (decode a))) (piCode (fun _ _ => False) a b).

Lemma pTag_small a g : small (pTag a g).
Proof.
  apply wrap_ok; [apply pack_ok|]. apply wrap_ok; [apply read_small|].
  apply wrap_ok; apply read_small.
Qed.

Lemma pSort_in n : pSort n ∈ˢ pointedUniverse (S n).
Proof. apply relabel_in; [apply pack_ok|apply sort_in]. Qed.

Lemma select_sort n b : select (pSort n) b = token b.
Proof.
  unfold select. apply iteV_true. unfold pSort, relabel, sortCode.
  rewrite !decode_code. apply token_in.
Qed.

Lemma pPi_congr {a : V} {b b' : V -> V} :
  (forall x, x ∈ˢ decode a -> b x = b' x) -> pPi a b = pPi a b'.
Proof.
  intro h. unfold pPi. now rewrite (graph_congr h), (piCode_congr _ h).
Qed.

Lemma pPi_in {u v : nat} {a : V} {b : V -> V} :
  a ∈ˢ pointedUniverse u ->
  (forall x, x ∈ˢ decode a -> b x ∈ˢ pointedUniverse v) ->
  pPi a b ∈ˢ pointedUniverse (imaxNat u v).
Proof.
  intros ha hb. apply relabel_in; [apply pTag_small|].
  now apply piCode_in.
Qed.

Lemma read_pi {u : nat} {a : V} {b : V -> V} :
  a ∈ˢ pointedUniverse u ->
  read (pPi a b) = wrap (pack (num 2)) (wrap (read a)
    (wrap (read (b (select a false))) (read (b (select a true))))).
Proof.
  intro ha. unfold pPi, relabel. rewrite read_code by apply pTag_small.
  unfold pTag. rewrite (app_graph (@select_in a u false ha)), (app_graph (@select_in a u true ha)).
  reflexivity.
Qed.

End Labels.

(** The derivation induction and substitution lemmas below adapt
    EquationsEval to these small tags. They apply to all LeanPort
    expressions, including arbitrary intermediate conversions. *)
Section Evaluation.
Context {V : Type} `{ST : SetTheory V}.
Variable ls : list nat.

Definition pPush (x : V) (rho : nat -> V) (i : nat) :=
  match i with 0 => x | S j => rho j end.

Fixpoint pEval (rho : nat -> V) (e : VExpr) : V :=
  match e with
  | VBVar i => rho i
  | VSort u => pSort (vlevel_eval ls u)
  | VConst _ _ => pt
  | VApp f a => app (pEval rho f) (pEval rho a)
  | VLam A b => lamV (decode (pEval rho A))
                      (fun x => pEval (pPush x rho) b)
  | VForallE A B => pPi (pEval rho A)
                           (fun x => pEval (pPush x rho) B)
  end.

Lemma pEval_liftN e : forall k rho rho',
  (forall i, rho' (vliftVar 1 i k) = rho i) ->
  pEval rho' (vliftN 1 k e) = pEval rho e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros k rho rho' Hr; cbn [pEval vliftN]; try reflexivity.
  - apply Hr.
  - rewrite (IHf _ _ _ Hr), (IHa _ _ _ Hr). reflexivity.
  - rewrite (IHA _ _ _ Hr). apply lamV_congr. intros x _.
    apply IHb. intros [|i]; [reflexivity|].
    specialize (Hr i). unfold vliftVar in *.
    change (pPush x rho' (if i <? k then S i else S (S i)) = rho i).
    destruct (i <? k); exact Hr.
  - rewrite (IHA _ _ _ Hr). apply pPi_congr. intros x _.
    apply IHB. intros [|i]; [reflexivity|].
    specialize (Hr i). unfold vliftVar in *.
    change (pPush x rho' (if i <? k then S i else S (S i)) = rho i).
    destruct (i <? k); exact Hr.
Qed.

Lemma pEval_lift e rho x :
  pEval (pPush x rho) (vlift e) = pEval rho e.
Proof. apply pEval_liftN. intros i. reflexivity. Qed.

Lemma pEval_subst e : forall s rho rho',
  (forall i, pEval rho (s i) = rho' i) ->
  pEval rho (vsubst s e) = pEval rho' e.
Proof.
  induction e as [i|u|c us|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros s rho rho' Hr; cbn [pEval vsubst]; try reflexivity.
  - apply Hr.
  - rewrite (IHf _ _ _ Hr), (IHa _ _ _ Hr). reflexivity.
  - rewrite (IHA _ _ _ Hr). apply lamV_congr. intros x _.
    apply IHb. intros [|i]; [reflexivity|].
    cbn [vsubst_lift pPush]. rewrite pEval_lift. apply Hr.
  - rewrite (IHA _ _ _ Hr). apply pPi_congr. intros x _.
    apply IHB. intros [|i]; [reflexivity|].
    cbn [vsubst_lift pPush]. rewrite pEval_lift. apply Hr.
Qed.

Lemma pEval_inst e a rho :
  pEval rho (vinst0 e a) =
    pEval (pPush (pEval rho a) rho) e.
Proof.
  rewrite vinst_eq_vsubst. apply pEval_subst. intros [|i]; reflexivity.
Qed.

Inductive pVal : list VExpr -> (nat -> V) -> Prop :=
| pc_nil : forall rho, pVal [] rho
| pc_cons : forall G A rho x, pVal G rho ->
    x ∈ˢ decode (pEval rho A) -> pVal (A :: G) (pPush x rho).

Lemma pEval_lookup {G i A} (H : VLookup G i A) :
  forall rho, pVal G rho -> rho i ∈ˢ decode (pEval rho A).
Proof.
  induction H; intros rho Hr; inversion Hr; subst;
    rewrite pEval_lift; cbn [pPush]; auto.
Qed.

Lemma pEval_sort rho u : decode (pEval rho (VSort u)) =
  pointedUniverse (vlevel_eval ls u).
Proof. cbn [pEval]. unfold pSort, relabel, sortCode. now rewrite !decode_code. Qed.

Lemma pEval_pi rho A B : decode (pEval rho (VForallE A B)) =
  piV (decode (pEval rho A)) (fun x => decode (pEval (pPush x rho) B)).
Proof. cbn [pEval]. unfold pPi, relabel, piCode. now rewrite !decode_code. Qed.

Definition pEq G e e' A : Prop :=
  forall rho, pVal G rho ->
    pEval rho e = pEval rho e' /\
    pEval rho e ∈ˢ decode (pEval rho A).

Lemma pEq_type {G A A' u} (H : pEq G A A' (VSort u))
    {rho} (Hr : pVal G rho) :
  pEval rho A ∈ˢ pointedUniverse (vlevel_eval ls u).
Proof.
  rewrite <- (pEval_sort rho u). exact (proj2 (H rho Hr)).
Qed.

Lemma pEq_fibre {G A B u} (H : pEq (A :: G) B B (VSort u))
    {rho} (Hr : pVal G rho) :
  forall x, x ∈ˢ decode (pEval rho A) ->
    IsTy (decode (pEval (pPush x rho) B)).
Proof.
  intros x Hx. pose proof (pEq_type H (pc_cons A x Hr Hx)) as Hb.
  exact (IsTy_of_mem_typeU (proj1 (in_pointed Hb))).
Qed.

Theorem pEq_strong {U G e e' A} :
  VIsDefEqStrong venv_empty U G e e' A -> pEq G e e' A.
Proof.
  intro H. induction H as
    [G i A u Hlk Hu HA IHA
    |G e e' A H IH
    |G e1 e2 e3 A H1 IH1 H2 IH2
    |G l l' Hl Hl' He
    |G c ci us us' u Hc
    |G A B f f' a a' u v Hu Hv HA IHA HB IHB Hf IHf Ha IHa HT IHT
    |G A A' B b b' u v Hu Hv HA IHA HB IHB HB' IHB' Hb IHb Hb' IHb'
    |G A A' B B' u v Hu Hv HA IHA HB IHB HB' IHB'
    |G e1 e2 A B u Hu HA IHA He IHe
    |G A B b a u v Hu Hv HA IHA HB IHB Hb IHb Ha IHa HT IHT HE IHE
    |G A B e u v Hu Hv HA IHA HB IHB HB' IHB' He IHe He' IHe' HA' IHA'
    |G p h h' Hp IHp Hh IHh Hh' IHh'
    |G df us u Hdf];
    intros rho Hr.
  - split; [reflexivity|]. exact (pEval_lookup Hlk Hr).
  - destruct (IH rho Hr) as [E Hm]. rewrite <- E. auto.
  - destruct (IH1 rho Hr) as [E1 Hm]. split; [|exact Hm].
    rewrite E1. exact (proj1 (IH2 rho Hr)).
  - split.
    + cbn [pEval]. now rewrite (He ls).
    + rewrite pEval_sort. apply pSort_in.
  - discriminate Hc.
  - split.
    + cbn [pEval]. now rewrite (proj1 (IHf rho Hr)), (proj1 (IHa rho Hr)).
    + rewrite pEval_inst.
      pose proof (proj2 (IHf rho Hr)) as Hm. rewrite pEval_pi in Hm.
      exact (app_mem_piV Hm (proj2 (IHa rho Hr))).
  - split.
    + cbn [pEval]. rewrite <- (proj1 (IHA rho Hr)).
      apply lamV_congr. intros x Hx. exact (proj1 (IHb _ (pc_cons A x Hr Hx))).
    + rewrite pEval_pi. apply lamV_mem.
      * intros x Hx. exact (proj2 (IHb _ (pc_cons A x Hr Hx))).
      * exact (pEq_fibre IHB Hr).
  - split.
    + cbn [pEval]. rewrite <- (proj1 (IHA rho Hr)).
      apply pPi_congr. intros x Hx. exact (proj1 (IHB _ (pc_cons A x Hr Hx))).
    + rewrite pEval_sort. cbn [vlevel_eval].
      assert (Him : forall i j, vlevel_imax_nat i j = imaxNat i j).
      { intros i [|j]; reflexivity. }
      rewrite Him. apply pPi_in.
      * exact (pEq_type IHA Hr).
      * intros x Hx. exact (pEq_type IHB (pc_cons A x Hr Hx)).
  - rewrite <- (proj1 (IHA rho Hr)). exact (IHe rho Hr).
  - assert (E : pEval rho (VApp (VLam A b) a) = pEval rho (vinst0 b a)).
    { rewrite pEval_inst.
      exact (app_lamV (fun x => pEval (pPush x rho) b) (proj2 (IHa rho Hr))). }
    split; [exact E|]. rewrite E. exact (proj2 (IHE rho Hr)).
  - pose proof (proj2 (IHe rho Hr)) as Hm. rewrite pEval_pi in Hm.
    assert (E : pEval rho (VLam A (VApp (vlift e) (VBVar 0))) = pEval rho e).
    { transitivity (lamV (decode (pEval rho A)) (fun x => app (pEval rho e) x)).
      - apply lamV_congr. intros x _. cbn [pEval pPush].
        now rewrite pEval_lift.
      - exact (lamV_eta Hm (pEq_fibre IHB Hr)). }
    split; [exact E|]. rewrite E. exact (proj2 (IHe rho Hr)).
  - pose proof (proj2 (proj2 (in_pointed (pEq_type IHp Hr))) eq_refl) as H0.
    split; [|exact (proj2 (IHh rho Hr))].
    rewrite (eq_pt_of_mem_univ_zero H0 (proj2 (IHh rho Hr))).
    symmetry. exact (eq_pt_of_mem_univ_zero H0 (proj2 (IHh' rho Hr))).
  - exact (False_rect _ Hdf).
Qed.

Theorem pEq_sound {U G e e' A} :
  VCtxWF venv_empty U G -> VIsDefEq venv_empty U G e e' A ->
  pEq G e e' A.
Proof.
  intros HG He. exact (pEq_strong (VIsDefEq_strong VEnvWF_empty HG He)).
Qed.

End Evaluation.

Print Assumptions pEq_sound.
