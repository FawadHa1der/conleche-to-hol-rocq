(** Choose a branch by the observations on a selector, then close
    its tokens relative to the requested fibre. This makes the result
    an element even when the unselected input has a different type. *)
From Joint Require Export PromoteGraph.
From Joint Require Import MarkedEval.
Set Implicit Arguments.
Unset Strict Implicit.

Definition pick (A i x y : Val) : Val := fun t =>
  D A t /\ exists s, ((i tau /\ x s) \/ (i tau' /\ y s)) /\ below s t.

Lemma pick_el A i x y : El A (pick A i x y).
Proof.
  split; [intros t h; exact (proj1 h)|].
  intros s t [_ [u [h us]]] d st.
  exact (conj d (ex_intro _ u (conj h (below_trans us st)))).
Qed.

(** The fibre, selector and selected branch may be observed at
    different stages. Two joins suffice to observe all three at once. *)
Lemma common_stage (A i x : Assignment -> Val) J p s t u w :
  regular A -> regular i -> regular x -> rises J p -> joins J p s ->
  A s t -> i s u -> x s w ->
  exists k, active J k /\ A (p k) t /\ i (p k) u /\ x (p k) w.
Proof.
  intros a b c r j h g f.
  destruct (proj1 (directed a r j t) h) as [l [al hl]].
  destruct (proj1 (directed b r j u) g) as [m [am gm]].
  destruct (proj1 (directed c r j w) f) as [n [an fn]].
  destruct (@join J l m al am) as [k [ak [lk mk]]].
  destruct (@join J k n ak an) as [z [az [kz nz]]].
  exists z. split; [exact az|]. split.
  - exact (@regular_chain A J p a r k z ak az kz t (@regular_chain A J p a r l k al ak lk t hl)).
  - exact (conj (@regular_chain i J p b r k z ak az kz u (@regular_chain i J p b r m k am ak mk u gm))
      (@regular_chain x J p c r n z an az nz w fn)).
Qed.

Lemma pick_regular (A i x y : Assignment -> Val) :
  regular A -> regular i -> regular x -> regular y ->
  regular (fun s => pick (A s) (i s) (x s) (y s)).
Proof.
  intros a b c d. split.
  - intros s s' g t [h [u [z le]]].
    split; [exact (increasing a g h)|].
    exists u. split; [|exact le]. destruct z as [[k l]|[k l]].
    + left. exact (conj (increasing b g k) (increasing c g l)).
    + right. exact (conj (increasing b g k) (increasing d g l)).
  - intros J p s r j t. split.
    + intros [h [u [[[z l]|[z l]] le]]].
      * destruct (common_stage a b c r j h z l) as [k [ok [f [m n]]]].
        exists k. split; [exact ok|]. split; [exact f|]. exists u. auto.
      * destruct (common_stage a b d r j h z l) as [k [ok [f [m n]]]].
        exists k. split; [exact ok|]. split; [exact f|]. exists u. auto.
    + intros [k [ok [h [u [z le]]]]].
      assert (g : grows (p k) s).
      { intros n w hw. exact (proj2 (j n w) (ex_intro _ k (conj ok hw))). }
      split; [exact (increasing a g h)|].
      exists u. split; [|exact le]. destruct z as [[m n]|[m n]].
      * left. exact (conj (increasing b g m) (increasing c g n)).
      * right. exact (conj (increasing b g m) (increasing d g n)).
Qed.

Lemma pick_left S H A x y :
  (D S (ty atom) \/ forall A x y, El H A -> El A x -> El A y -> eqv x y) ->
  El H A -> El A x -> eqv (pick A (P S) x y) x.
Proof.
  intros [marker|thin] a e.
  - intro t. split.
    + intros [h [s [[[p z]|[p z]] le]]].
      * exact (proj2 e s t z h le).
      * contradiction (proj1 (excludes _) p).
    + intro h. split; [exact (proj1 e _ h)|]. exists t.
      exact (conj (or_introl (conj (proj1 (observes marker)) h)) (below_refl t)).
  - exact (thin _ _ _ a (pick_el _ _ _ _) e).
Qed.

Lemma pick_right S H A x y :
  (D S (ty atom) \/ forall A x y, El H A -> El A x -> El A y -> eqv x y) ->
  El H A -> El A y -> eqv (pick A (Q S) x y) y.
Proof.
  intros [marker|thin] a e.
  - intro t. split.
    + intros [h [s [[[p z]|[p z]] le]]].
      * contradiction (proj2 (excludes _) p).
      * exact (proj2 e s t z h le).
    + intro h. split; [exact (proj1 e _ h)|]. exists t.
      exact (conj (or_intror (conj (proj2 (observes marker)) h)) (below_refl t)).
  - exact (thin _ _ _ a (pick_el _ _ _ _) e).
Qed.

Print Assumptions pick_el.
Print Assumptions common_stage.
Print Assumptions pick_regular.
Print Assumptions pick_left.
Print Assumptions pick_right.
