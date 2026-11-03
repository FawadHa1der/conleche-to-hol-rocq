(** Telescope accessibility -> accessibility of the actual indexed
    constructor operator, Model/Env/LfpAcc.lean. The finite common bound
    and the tuple-occurrence support are constructed here. Premises are
    the per-field run invariants, not a caller-supplied FitAcc/model kit.
    This member-only stage has N=k; nested auxiliary groups are separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Tuple Access
  Syntax Denotes Semantics SpineModel HoleMono HoleAcc TupleTower TeleAcc
  HoleFrame IndexedCtor IndexedCtorAccess.
Import ListNotations.
Unset Implicit Arguments.
Module HoleFitAccessibility.
Module HM := HoleMonotonicity.
Module HA := HoleAccessibility.
Module TA := TelescopeAccessibility.
Module HF := MemberHoleFrames.
Module TT := TupleTowers.
Module F := Families.
Module T := Tuples.
Module A := Accessibility.
Module IC := IndexedConstructors.
Module IA := IndexedConstructorAccess.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Fixpoint finUnion (f : nat -> V) n := match n with 0=>E | S n=>A.binUnion C (finUnion f n) (f n) end.
Lemma subset_finUnion : forall f n i, i<n -> F.Subset C (f i) (finUnion f n).
Proof.
  intros f n; induction n; intros i hi z hz; [lia|].
  simpl; apply (A.mem_binUnion C H); destruct (Nat.eq_dec i n) as [->|hn]; [right; exact hz|left; apply IHn with (i:=i); [lia|exact hz]].
Qed.
Lemma finUnion_mem : forall w, w<>0 -> forall f n,
  (forall i, i<n -> f i ∈ P.tg C M w) -> finUnion f n ∈ P.tg C M w.
Proof.
  intros w hw f n; induction n; intro hf; [apply (F.empty_mem_tg C M H)|].
  simpl; unfold A.binUnion; apply (P.tg_union_mem M H); [apply (P.tg_positive M H); exact hw|].
  apply (P.tg_pair_mem M H); [apply (P.tg_positive M H); exact hw|apply IHn; intros; apply hf; lia|apply hf; lia].
Qed.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat)
  (w k : nat) (u : nat -> nat) (ids : nat -> list Expr) (params : nat -> V)
  (fields results : nat -> list (list Expr))
  (ord : nat -> nat -> nat -> bool) (af : nat -> nat -> nat -> (nat -> V) -> V).
Local Abbreviation indices := (HF.indices C M H cval env phi u ids params).
Local Abbreviation frame := (HF.frame C M H cval env phi k u ids params).
Local Abbreviation rel := (HF.accRel C M H cval env phi w k u ids params).
Local Abbreviation q := (HF.MemberQ k ids).
Definition baseTuple := A.emptyTup C M indices.
Definition ctorBound m j := TA.teleBound C M H cval env phi w (ord m j) (af m j) 0
  (nth j (fields m) []) (frame baseTuple).
Definition blockBound := finUnion (fun m=>finUnion (ctorBound m) (length(fields m))) k.
Lemma blockBound_small : HA.SmallAt C M w blockBound.
Proof.
  intros hw; apply finUnion_mem; [exact hw|intros m hm; apply finUnion_mem; [exact hw|intros j hj]].
  apply (TA.teleBound_mem C M H); exact hw.
Qed.
Hypothesis bound_agree : forall m, m<k -> forall j, j<length(fields m) -> forall l rho rho',
  TA.TAgr k (ord m j) l rho rho' -> af m j l rho=af m j l rho'.
Hypothesis ordinary_agree : forall m, m<k -> forall j, j<length(fields m) ->
  TA.OrdinaryReadings C M H cval env phi k (ord m j) 0 (nth j (fields m) []).
Hypothesis fields_accessible : forall m, m<k -> forall j, j<length(fields m) ->
  TA.TeleAccP C M H cval env phi w (af m j) 0 q rel (nth j (fields m) []).
Hypothesis results_agree : forall m, m<k -> forall j, j<length(fields m) -> forall x y,
  T.InTupleSpace C M w k indices x -> T.InTupleSpace C M w k indices y -> forall xs,
  HM.SpineFit cval env phi (frame x) (nth j (fields m) []) xs ->
  HM.SpineFit cval env phi (frame y) (nth j (fields m) []) xs ->
  forall e, In e (nth j (results m) []) ->
    interp cval env phi (HM.consList xs (frame x)) e=interp cval env phi (HM.consList xs (frame y)) e.
Theorem fields_fitAcc : IA.FitAcc C M H cval env phi w k u indices frame fields results blockBound.
Proof.
  intros x hx m idx j fs xs hm hi [hfs [hsp hidx]].
  assert (hj : j<length(fields m)) by (apply nth_error_Some; rewrite hfs; discriminate).
  assert (hefs : nth j (fields m) [] = fs) by (apply nth_error_nth; exact hfs).
  pose proof (ordinary_agree m hm j hj) as hord; rewrite hefs in hord.
  pose proof (fields_accessible m hm j hj) as htele; rewrite hefs in htele.
  destruct (TA.teleBound_support C M H cval env phi w k (ord m j) (af m j) (bound_agree m hm j hj)
    fs 0 q rel hord htele (frame x) (HF.accRel_refl C M H cval env phi w k u ids params x hx) xs hsp)
    as [b [g [hb [hg hs]]]].
  assert (hbase : T.InTupleSpace C M w k indices baseTuple) by apply (A.emptyTup_mem C M H).
  assert (hrel : rel (frame x) (frame baseTuple)) by (exists x,baseTuple; repeat split; auto).
  assert (hebound : TA.teleBound C M H cval env phi w (ord m j) (af m j) 0 fs (frame x)=ctorBound m j).
  { unfold ctorBound; rewrite hefs; apply (TA.teleBound_agr C M H cval env phi w k (ord m j) (af m j));
      [exact (bound_agree m hm j hj)|exact hord|exact (HF.accRel_tagr C M H cval env phi w k u ids params _ _ hrel (ord m j))]. }
  set (pred := fun b=>HF.FitsOcc C M H cval env phi k ids params (g b)).
  exists (P.sep C M b pred),(fun b=>HF.occOf C M k u (g b)); split.
  - intros a ha; apply (P.mem_sep M H) in ha as [ha _]; pose proof (hb a ha) as hh; rewrite hebound in hh.
    apply (subset_finUnion _ k m hm); apply (subset_finUnion _ (length(fields m)) j hj); exact hh.
  - split.
    + intros a ha; apply (P.mem_sep M H) in ha as [ha hp]; apply (HF.inTup_occOf C M H cval env phi k u ids params x (g a));
      [exact (proj1(hg a ha))|exact hp|exact (proj2(hg a ha))].
    + intros y hy hheld.
      assert (hsp' : HM.SpineFit cval env phi (frame y) fs xs).
      { apply (hs (frame y)); [exists x,y; repeat split; auto|].
        intros a ha; destruct (P.decide M (pred a)) as [hp|hp].
        - apply (HF.holds_of_inTup C M H cval env phi k u ids params y (g a));
          [exact (proj1(hg a ha))|exact hp|apply hheld; apply (P.mem_sep M H); auto].
        - apply (HF.holds_of_nofit C M H cval env phi w k u ids params x y hx hy (g a));
          [exact (proj1(hg a ha))|exact hp|exact (proj2(hg a ha))]. }
      split; [exact hfs|split; [exact hsp'|]].
      unfold IC.indexValue in *.
      assert (he : map (interp cval env phi (HM.consList xs (frame x))) (nth j (results m) [])=
        map (interp cval env phi (HM.consList xs (frame y))) (nth j (results m) [])).
      { apply map_ext_in; intros e he; apply (results_agree m hm j hj x y hx hy xs); rewrite ?hefs; assumption. }
      unfold ST in he; rewrite <- he; exact hidx.
Qed.
Context (TupleExt : forall f g : nat -> V, (forall n,f n=g n)->f=g)
  (TreeMeta : P.Meta(A.BT V)).
Hypothesis fields_bound : forall x, T.InTupleSpace C M w k indices x -> forall m, m<k -> forall fs, In fs (fields m) ->
  w<>0 -> TT.BoundS C M w (TT.teleOfFields C M H cval env phi (frame x) fs).
Theorem fields_closed : exists l, T.IsClosedTuple C M w k indices
  (IC.operator C M H cval env phi w u indices frame fields results) l.
Proof.
  apply (IA.fitAcc_closed C M H cval env phi w k u indices frame fields results TupleExt TreeMeta blockBound);
    [exact blockBound_small|exact fields_fitAcc|exact fields_bound].
Qed.
Theorem fields_constructor_mem : forall m idx j fs xs, m<k -> idx ∈ indices m ->
  IA.FitsAt C M H cval env phi u frame fields results (IC.carrier C M H cval env phi w k u indices frame fields results) m idx j fs xs ->
  IC.injection C M w j xs ∈ P.app C M (IC.carrier C M H cval env phi w k u indices frame fields results m) idx.
Proof.
  apply (IA.constructor_mem_accessible_carrier C M H cval env phi w k u indices frame fields results TupleExt TreeMeta blockBound);
    [exact blockBound_small|exact fields_fitAcc|exact fields_bound].
Qed.
End Derived.
End HoleFitAccessibility.
Print Assumptions HoleFitAccessibility.fields_fitAcc.
Print Assumptions HoleFitAccessibility.fields_constructor_mem.
