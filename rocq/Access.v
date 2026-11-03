(** Bounded accessibility and small closure witnesses, SetModel/Access.lean.
    TRUST BOUNDARY: the positive-level closure proof additionally receives
    [TreeMeta : P.Meta (BT V)] (choice of a Brouwer tree from a nonempty
    predicate) and [TupleExt] (functional extensionality for nat -> V).
    These are explicit classical META-logic parameters matching upstream
    Classical.choose and funext. They are not fields of P.Ops/P.Laws or
    the existing Meta V, and appear in each dependent capstone signature. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Sigma Omega TaggedSum.
Unset Implicit Arguments.
Module Accessibility.
Module F := Families.
Module T := Tuples.
Module TS := TaggedSums.
Inductive BT (V : Type) : Type := Leaf : BT V | Node : (V -> BT V) -> BT V.
Arguments Leaf {V}.
Arguments Node {V} _.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation Pt := (P.pt C M).
Local Notation "'ap'" := (P.app C M).
Definition InTup k (is x : nat -> V) (t : nat * (V * V)) :=
  fst t < k /\ fst (snd t) ∈ is (fst t) /\ snd (snd t) ∈ ap (x (fst t)) (fst (snd t)).
Definition AccTuple w ki (isi : nat -> V) ko (iso : nat -> V) (phi : (nat -> V) -> nat -> V) a :=
  forall x, T.InTupleSpace C M w ki isi x -> forall m, m < ko -> forall i, i ∈ iso m -> forall y,
  y ∈ ap (phi x m) i -> exists b (g : V -> nat * (V * V)),
    F.Subset C b a /\ (forall j, j ∈ b -> InTup ki isi x (g j)) /\
    forall x', T.InTupleSpace C M w ki isi x' -> (forall j, j ∈ b -> InTup ki isi x' (g j)) -> y ∈ ap (phi x' m) i.
Fixpoint accPathsN a n := match n with 0 => P.unit C M | S n => P.sigmaPairs C a (fun _ => accPathsN a n) end.
Definition accPaths a := TS.natUnion C M (accPathsN a).
Lemma pt_mem_accPaths : forall a, Pt ∈ accPaths a.
Proof. intro a; apply (TS.mem_natUnion C M H); exists 0; apply (P.mem_sing H); reflexivity. Qed.
Lemma kpair_mem_accPaths : forall a x p, x ∈ a -> p ∈ accPaths a -> P.kpair C x p ∈ accPaths a.
Proof.
  intros a x p hx hp; apply (TS.mem_natUnion C M H) in hp as [n hn]; apply (TS.mem_natUnion C M H); exists (S n).
  apply (P.mem_sigmaPairs H); exists x,p; auto.
Qed.
Lemma accPaths_mem : forall w a, w <> 0 -> a ∈ P.tg C M w -> accPaths a ∈ P.tg C M w.
Proof.
  intros w a hw ha; apply (TS.natUnion_mem_tg_pos C M H); [exact hw|intro n; induction n].
  - apply (@P.tg_mono V C M H w 0 (P.unit C M) (Nat.le_0_l w)).
    apply (P.mem_prop M H); intros z hz; exact (proj1 (P.mem_sing H _ _) hz).
  - apply (P.tg_sigmaPairs_mem M H); [exact (@P.tg_positive V C M H w hw)|exact ha|auto].
Qed.
Definition binUnion a b := P.union C (P.pair C a b).
Lemma mem_binUnion : forall a b z, z ∈ binUnion a b <-> z ∈ a \/ z ∈ b.
Proof.
  intros a b z; unfold binUnion; rewrite (P.union_spec H); split.
  - intros [s [hs hz]]; apply (P.pair_spec H) in hs as [-> | ->]; auto.
  - intros [ha|hb]; [exists a|exists b]; split; auto; apply (P.pair_spec H); auto.
Qed.
Definition emptyTup (is : nat -> V) := fun m => F.famOf C M (fun _ => E) (is m).
Definition unionTup (is : nat -> V) a (g : V -> nat -> V) := fun m =>
  F.famOf C M (fun i => P.union C (P.image C (fun j => ap (g j m) i) a)) (is m).
Fixpoint stage (is : nat -> V) (phi : (nat -> V) -> nat -> V) a (t : BT V) : nat -> V :=
  match t with Leaf => emptyTup is | Node f => phi (unionTup is a (fun j => stage is phi a (f j))) end.
Fixpoint code a (t : BT V) := match t with
  | Leaf => E
  | Node f => binUnion (P.unit C M) (P.union C (P.image C (fun j => P.image C (P.kpair C j) (code a (f j))) a))
  end.
Lemma mem_code_node : forall a f p, p ∈ code a (Node f) <->
  p = Pt \/ exists j, j ∈ a /\ exists q, q ∈ code a (f j) /\ p = P.kpair C j q.
Proof.
  intros a f p; cbn [code]; rewrite mem_binUnion; unfold P.unit at 1; rewrite (P.mem_sing H); split.
  - intros [he|hp]; [auto|right]. apply (P.union_spec H) in hp as [s [hs hp]].
    apply (P.image_spec H) in hs as [j [hj ->]]; apply (P.image_spec H) in hp as [q [hq he]].
    exists j; split; [exact hj|exists q; auto].
  - intros [he|[j [hj [q [hq he]]]]]; [auto|right; subst p].
    apply (P.union_spec H); exists (P.image C (P.kpair C j) (code a (f j))); split.
    + apply (P.image_spec H); exists j; auto.
    + apply (P.image_spec H); exists q; auto.
Qed.
Lemma code_sub : forall a t, F.Subset C (code a t) (accPaths a).
Proof.
  intros a t; induction t as [|f ih].
  - apply (F.empty_subset C M H).
  - intros p hp; apply mem_code_node in hp as [->|[j [hj [q [hq ->]]]]].
    + apply pt_mem_accPaths.
    + apply kpair_mem_accPaths; [exact hj|exact (ih j q hq)].
Qed.
Lemma code_children : forall a f g, code a (Node f) = code a (Node g) -> forall j, j ∈ a -> code a (f j) = code a (g j).
Proof.
  intros a f g he j hj; apply (P.ext H); intro q; split; intro hq.
  - assert (hk : P.kpair C j q ∈ code a (Node g)).
    { rewrite <- he; apply mem_code_node; right; exists j; split; [exact hj|exists q; auto]. }
    apply mem_code_node in hk as [hk|[j' [hj' [q' [hq' hk]]]]].
    + exfalso; exact (P.pt_ne_kpair M H j q (eq_sym hk)).
    + apply (P.kpair_inj H) in hk as [hej heq]; subst j'; subst q'; exact hq'.
  - assert (hk : P.kpair C j q ∈ code a (Node f)).
    { rewrite he; apply mem_code_node; right; exists j; split; [exact hj|exists q; auto]. }
    apply mem_code_node in hk as [hk|[j' [hj' [q' [hq' hk]]]]].
    + exfalso; exact (P.pt_ne_kpair M H j q (eq_sym hk)).
    + apply (P.kpair_inj H) in hk as [hej heq]; subst j'; subst q'; exact hq'.
Qed.
Context (TupleExt : forall f g : nat -> V, (forall n, f n = g n) -> f = g).
Lemma stage_eq_of_code : forall is phi a t t', code a t = code a t' -> stage is phi a t = stage is phi a t'.
Proof.
  intros is phi a t; induction t as [|f ih]; intros [|g] he; [reflexivity| | |].
  - exfalso; assert (hp : Pt ∈ code a (Node g)) by (apply mem_code_node; auto).
    rewrite <- he in hp; exact (P.not_mem_empty M H Pt hp).
  - exfalso; assert (hp : Pt ∈ code a (Node f)) by (apply mem_code_node; auto).
    rewrite he in hp; exact (P.not_mem_empty M H Pt hp).
  - simpl; f_equal; apply TupleExt; intro m; apply (F.famOf_congr C M H); intros i hi.
    f_equal; apply (P.image_congr H); intros j hj; rewrite (ih j (g j) (code_children a f g he j hj)); reflexivity.
Qed.
Lemma emptyTup_mem : forall w k is, T.InTupleSpace C M w k is (emptyTup is).
Proof. intros w k is m hm; apply (F.famOf_mem_famSpace C M H); intros; apply (F.empty_mem_strictU C M H). Qed.
Lemma unionTup_mem : forall w k is a g, w <> 0 -> a ∈ P.tg C M w ->
  (forall j, j ∈ a -> T.InTupleSpace C M w k is (g j)) -> T.InTupleSpace C M w k is (unionTup is a g).
Proof.
  intros w k is a g hw ha hg m hm; apply (F.famOf_mem_famSpace C M H); intros i hi.
  apply (F.strictU_famUnion_mem C M H); [exact hw|exact ha|].
  intros j hj; exact (F.famSpace_app C M H w (is m) (g j m) i (hg j hj m hm) hi).
Qed.
Lemma stage_mem : forall w k is phi a, w <> 0 -> a ∈ P.tg C M w -> T.MapsTuple C M w k is phi ->
  forall t, T.InTupleSpace C M w k is (stage is phi a t).
Proof.
  intros w k is phi a hw ha hmaps t; induction t as [|f ih]; simpl.
  - apply emptyTup_mem.
  - apply hmaps; apply (unionTup_mem w k is a _ hw ha); auto.
Qed.
Context (TreeMeta : P.Meta (BT V)).
Definition pick a c := if P.decide M (exists t, code a t = c) then P.select TreeMeta (fun t => code a t = c) else Leaf.
Lemma pick_code : forall a t, code a (pick a (code a t)) = code a t.
Proof.
  intros a t; unfold pick; destruct (P.decide M (exists t', code a t' = code a t)) as [he|hn].
  - apply (P.select_spec TreeMeta); exact he.
  - exfalso; apply hn; exists t; reflexivity.
Qed.
Definition limTup (is : nat -> V) phi a := fun m => F.famOf C M
  (fun i => P.union C (P.image C (fun c => ap (stage is phi a (pick a c) m) i) (P.power C (accPaths a)))) (is m).
Lemma mem_limTup : forall is phi a m i y, i ∈ is m ->
  (y ∈ ap (limTup is phi a m) i <-> exists t, y ∈ ap (stage is phi a t m) i).
Proof.
  intros is phi a m i y hi; unfold limTup; rewrite (F.app_famOf C M H _ _ i hi), (P.union_spec H); split.
  - intros [s [hs hy]]; apply (P.image_spec H) in hs as [c [hc ->]]; exists (pick a c); exact hy.
  - intros [t ht]; exists (ap (stage is phi a (pick a (code a t)) m) i); split.
    + apply (P.image_spec H); exists (code a t); split; [apply (P.power_spec H); apply code_sub|reflexivity].
    + rewrite (stage_eq_of_code is phi a _ t (pick_code a t)); exact ht.
Qed.
Lemma limTup_mem : forall w k is phi a, w <> 0 -> a ∈ P.tg C M w -> T.MapsTuple C M w k is phi ->
  T.InTupleSpace C M w k is (limTup is phi a).
Proof.
  intros w k is phi a hw ha hmaps m hm; apply (F.famOf_mem_famSpace C M H); intros i hi.
  apply (F.strictU_famUnion_mem C M H); [exact hw| |].
  - apply (P.tg_power_mem H); [exact (@P.tg_positive V C M H w hw)|apply accPaths_mem; assumption].
  - intros c hc; exact (F.famSpace_app C M H w (is m) _ i (stage_mem w k is phi a hw ha hmaps _ m hm) hi).
Qed.
Lemma mem_unionTup : forall is a g m i y, i ∈ is m ->
  (y ∈ ap (unionTup is a g m) i <-> exists j, j ∈ a /\ y ∈ ap (g j m) i).
Proof.
  intros is a g m i y hi; unfold unionTup; rewrite (F.app_famOf C M H _ _ i hi), (P.union_spec H); split.
  - intros [s [hs hy]]; apply (P.image_spec H) in hs as [j [hj ->]]; exists j; auto.
  - intros [j [hj hy]]; exists (ap (g j m) i); split; [apply (P.image_spec H); exists j; auto|exact hy].
Qed.
Lemma closed_of_acc : forall w k is phi a, w <> 0 -> a ∈ P.tg C M w -> T.MapsTuple C M w k is phi ->
  AccTuple w k is k is phi a -> exists l, T.IsClosedTuple C M w k is phi l.
Proof.
  intros w k is phi a hw ha hmaps hacc; exists (limTup is phi a); split; [apply limTup_mem; assumption|].
  intros m hm i hi x hx; destruct (hacc _ (limTup_mem w k is phi a hw ha hmaps) m hm i hi x hx) as [b [g [hba [hg hsupp]]]].
  assert (ht : forall j, j ∈ b -> exists t, snd (snd (g j)) ∈ ap (stage is phi a t (fst (g j))) (fst (snd (g j)))).
  { intros j hj; destruct (hg j hj) as [hgm [hgi hgy]]; apply (mem_limTup is phi a _ _ _ hgi); exact hgy. }
  set (f := fun j => if P.decide M (j ∈ b) then
    P.select TreeMeta (fun t => snd (snd (g j)) ∈ ap (stage is phi a t (fst (g j))) (fst (snd (g j)))) else Leaf).
  apply (mem_limTup is phi a m i x hi); exists (Node f); simpl; apply hsupp.
  - apply (unionTup_mem w k is a _ hw ha); intros j hj; apply stage_mem; assumption.
  - intros j hj; destruct (hg j hj) as [hgm [hgi hgy]]; repeat split; try assumption.
    apply (mem_unionTup is a _ _ _ _ hgi); exists j; split; [exact (hba j hj)|].
    unfold f; destruct (P.decide M (j ∈ b)) as [hj'|hn]; [apply (P.select_spec TreeMeta); apply ht; exact hj|contradiction].
Qed.
Lemma closedTuple_zero : forall k is phi, T.MapsTuple C M 0 k is phi ->
  exists l, T.IsClosedTuple C M 0 k is phi l.
Proof.
  intros k is phi hmaps; set (top := fun m => F.famOf C M (fun _ => P.unit C M) (is m)).
  assert (htop : T.InTupleSpace C M 0 k is top).
  { intros m hm; apply (F.famOf_mem_famSpace C M H); intros i hi; apply (P.mem_prop M H); intros z hz; exact (proj1 (P.mem_sing H _ _) hz). }
  exists top; split; [exact htop|]. intros m hm i hi y hy; unfold top; rewrite (F.app_famOf C M H _ _ i hi).
  pose proof (F.famSpace_app C M H 0 (is m) (phi top m) i (hmaps top htop m hm) hi) as hf.
  apply (P.mem_sing H); exact (proj1 (P.mem_prop M H _) hf y hy).
Qed.
Definition AccW w k is phi := exists a, (w <> 0 -> a ∈ P.tg C M w) /\ AccTuple w k is k is phi a.
Lemma AccW_closed : forall w k is phi, AccW w k is phi -> T.MapsTuple C M w k is phi ->
  exists l, T.IsClosedTuple C M w k is phi l.
Proof.
  intros [|w] k is phi [a [ha hacc]] hm; [apply closedTuple_zero; exact hm|].
  apply (closed_of_acc (S w) k is phi a); try assumption; [discriminate|apply ha; discriminate].
Qed.
Lemma AccTuple_mono : forall w k is phi a, AccTuple w k is k is phi a -> T.MonoTuple C M w k is phi.
Proof.
  intros w k is phi a hacc x y hx hy hxy m hm i hi z hz.
  destruct (hacc x hx m hm i hi z hz) as [b [g [hba [hg hs]]]].
  apply (hs y hy); intros j hj; destruct (hg j hj) as [hgm [hgi hgy]]; repeat split; auto.
  exact (hxy _ hgm _ hgi _ hgy).
Qed.
Lemma AccW_mono : forall w k is phi, AccW w k is phi -> T.MonoTuple C M w k is phi.
Proof. intros w k is phi [a [_ ha]]; apply (AccTuple_mono w k is phi a ha). Qed.
Definition AccRead w k is (reading : (nat -> V) -> V) a :=
  forall x, T.InTupleSpace C M w k is x -> forall z, z ∈ reading x ->
    exists b (g : V -> nat * (V * V)), F.Subset C b a /\ (forall j, j ∈ b -> InTup k is x (g j)) /\
      forall x', T.InTupleSpace C M w k is x' -> (forall j, j ∈ b -> InTup k is x' (g j)) -> z ∈ reading x'.
Lemma accRead_const : forall w k is value a, AccRead w k is (fun _ => value) a.
Proof.
  intros w k is value a x hx z hz; exists E,(fun _ => (0,(E,E))); split; [apply (F.empty_subset C M H)|]; split.
  - intros j hj; exfalso; exact (P.not_mem_empty M H j hj).
  - intros; exact hz.
Qed.
Lemma accRead_hole : forall w k is m i a, m < k -> i ∈ is m -> Pt ∈ a -> AccRead w k is (fun x => ap (x m) i) a.
Proof.
  intros w k is m i a hm hi ha x hx z hz; exists (P.unit C M),(fun _ => (m,(i,z))); split.
  - intros j hj; apply (P.mem_sing H) in hj; now subst j.
  - split; [intros; repeat split; assumption|]. intros x' hx' hg.
    exact (proj2 (proj2 (hg Pt (proj2 (P.mem_sing H _ _) eq_refl)))).
Qed.
Lemma accRead_binUnion : forall w k is a g h, AccRead w k is g a -> AccRead w k is h a ->
  AccRead w k is (fun x => binUnion (g x) (h x)) a.
Proof.
  intros w k is a g h hg hh x hx z hz; apply mem_binUnion in hz as [hz|hz].
  - destruct (hg x hx z hz) as [b [f [hb [hf hs]]]]; exists b,f; split; [exact hb|split; [exact hf|]].
    intros x' hx' hf'; apply mem_binUnion; left; exact (hs x' hx' hf').
  - destruct (hh x hx z hz) as [b [f [hb [hf hs]]]]; exists b,f; split; [exact hb|split; [exact hf|]].
    intros x' hx' hf'; apply mem_binUnion; right; exact (hs x' hx' hf').
Qed.
Lemma accRead_image : forall w k is a h g, AccRead w k is g a ->
  AccRead w k is (fun x => P.image C h (g x)) a.
Proof.
  intros w k is a h g hg x hx z hz; apply (P.image_spec H) in hz as [y [hy ->]].
  destruct (hg x hx y hy) as [b [f [hb [hf hs]]]]; exists b,f; split; [exact hb|split; [exact hf|]].
  intros x' hx' hf'; apply (P.image_spec H); exists y; split; [exact (hs x' hx' hf')|reflexivity].
Qed.
Lemma accRead_sigma : forall w k is a d g, (forall j, j ∈ d -> AccRead w k is (g j) a) ->
  AccRead w k is (fun x => P.sigmaPairs C d (fun j => g j x)) a.
Proof.
  intros w k is a d g hg x hx z hz; apply (P.mem_sigmaPairs H) in hz as [j [y [hj [hy ->]]]].
  destruct (hg j hj x hx y hy) as [b [f [hb [hf hs]]]]; exists b,f; split; [exact hb|split; [exact hf|]].
  intros x' hx' hf'; apply (P.mem_sigmaPairs H); exists j,y; repeat split; auto; exact (hs x' hx' hf').
Qed.
End Derived.
End Accessibility.
Print Assumptions Accessibility.closed_of_acc.
