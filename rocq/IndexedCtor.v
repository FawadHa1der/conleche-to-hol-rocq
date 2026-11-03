(** The indexed constructor operator as primitive sets. Its fibre law is
    proved from the actual dependent tuple construction, not supplied in a
    model kit. Values match the source's member-local tagged payload
    [inj j (mkTower (fields ++ [pt]))], squashed to pt at level zero. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Family Sigma Tuple
  TaggedSum TupleTower Syntax Denotes Semantics HoleMono.
Import ListNotations.
Unset Implicit Arguments.
Module IndexedConstructors.
Module F := Families.
Module S := DependentPairs.
Module T := Tuples.
Module TT := TupleTowers.
Module TS := TaggedSums.
Module HM := HoleMonotonicity.
Section Derived.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Local Notation "x ∈ y" := (P.mem C x y) (at level 50).
Local Notation E := (P.empty C M).
Local Notation Pt := (P.pt C M).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variables (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Fixpoint guardedTele rho fs (q : (nat -> V) -> Prop) : TT.TeleS (S (length fs)) :=
  match fs with
  | [] => TT.tele_cons 0 (S.truthValue C M (q rho)) (fun _ => TT.tele_nil)
  | f::fs => TT.tele_cons (S (length fs)) (interp cval env phi rho f) (fun x => guardedTele (push x rho) fs q)
  end.
Definition fieldTower w rho fs q := TT.towerSet C M w (guardedTele rho fs q).
Theorem fieldTower_members : forall fs w rho q z,
  z ∈ fieldTower w rho fs q <-> exists xs,
    HM.SpineFit cval env phi rho fs xs /\ q (HM.consList xs rho) /\
    z = TT.tupW C M w (xs++[Pt]).
Proof.
  induction fs as [|f fs IH]; intros w rho q z; unfold fieldTower; simpl.
  - split.
    + intro hz; apply (S.mem_sigma_elim C M H) in hz as [x [y [hx [hy [h0 hp]]]]].
      apply (S.mem_truthValue C M H) in hx as [-> hq]. apply (S.mem_unitSetAt C M H) in hy.
      exists []; split; [exact I|split; [exact hq|]]. destruct w; [exact (h0 eq_refl)|].
      rewrite (hp ltac:(discriminate)),hy; reflexivity.
    + intros [xs [hf [hq he]]]; destruct xs; [|contradiction]; simpl in he,hq; subst z.
      destruct w.
      * apply (S.pt_mem_sigma C M H _ _ Pt Pt); [apply (S.mem_truthValue C M H); auto|exact (S.unitAt_mem_unitSetAt C M H 0)].
      * apply (S.spair_mem C M H); [discriminate|apply (S.mem_truthValue C M H); auto|exact (S.unitAt_mem_unitSetAt C M H (S w))].
  - split.
    + intro hz; apply (S.mem_sigma_elim C M H) in hz as [x [y [hx [hy [h0 hp]]]]].
      apply IH in hy as [xs [hf [hq he]]]. exists (x::xs); split; [auto|split; [exact hq|]].
      destruct w; [exact (h0 eq_refl)|]. rewrite (hp ltac:(discriminate)),he; reflexivity.
    + intros [xs [hf [hq he]]]; destruct xs as [|x xs]; [contradiction|]; simpl in hf,hq,he; destruct hf as [hx hf]; subst z.
      assert (ht : TT.tupW C M w (xs++[Pt]) ∈ TT.towerSet C M w (guardedTele (push x rho) fs q)).
      { apply IH; exists xs; auto. }
      destruct w.
      * eapply (S.pt_mem_sigma C M H); [exact hx|exact ht].
      * apply (S.spair_mem C M H); [discriminate|exact hx|exact ht].
Qed.
Lemma guardedTele_bound : forall fs w rho q,
  TT.BoundS C M w (TT.teleOfFields C M H cval env phi rho fs) ->
  TT.BoundS C M w (guardedTele rho fs q).
Proof.
  induction fs as [|f fs IH]; intros w rho q hb; simpl in *.
  - split; [exact (@P.tg_mono V C M H w 0 (S.truthValue C M (q rho)) (Nat.le_0_l w) (S.truthValue_prop C M H (q rho)))|auto].
  - destruct hb as [hf hb]; split; [exact hf|intros x hx; apply IH; apply hb; exact hx].
Qed.
Lemma fieldTower_type : forall fs w rho q,
  (w <> 0 -> TT.BoundS C M w (TT.teleOfFields C M H cval env phi rho fs)) ->
  fieldTower w rho fs q ∈ typeU w.
Proof.
  intros fs [|w] rho q hb.
  - apply (TT.towerSet_zero_prop C M H).
  - apply (TT.towerSet_mem_typeU C M H); apply guardedTele_bound; apply hb; discriminate.
Qed.
Theorem fieldTower_mono : forall fs w r q,
  HM.TeleMonoOn cval env phi r fs ->
  (forall s s', HM.underTele cval env phi r fs s s' -> q s -> q s') ->
  forall rho rho', r rho rho' -> F.Subset C (fieldTower w rho fs q) (fieldTower w rho' fs q).
Proof.
  intros fs w r q hm hq rho rho' hr z hz; apply fieldTower_members in hz as [xs [hf [hq0 he]]].
  apply fieldTower_members; exists xs; split.
  - eapply HM.spineFit_mono; eauto.
  - split; [eapply hq; [eapply HM.underTele_consList; eauto|exact hq0]|exact he].
Qed.
Definition indexValue w rho es := TT.tupW C M w (map (interp cval env phi rho) es).
(** The payload level [w] and index-tower level [iw] are independent.
    In particular, a Prop-valued family still distinguishes Type indices. *)
Definition ctorFibre w iw rho fs es idx := fieldTower w rho fs (fun sigma => indexValue iw sigma es = idx).
Lemma ctorFibre_members : forall w iw rho fs es idx z,
  z ∈ ctorFibre w iw rho fs es idx <-> exists xs,
    HM.SpineFit cval env phi rho fs xs /\ indexValue iw (HM.consList xs rho) es = idx /\
    z = TT.tupW C M w (xs++[Pt]).
Proof. intros; apply fieldTower_members. Qed.
Lemma ctorFibre_prop_nil : forall iw rho es idx z,
  z ∈ ctorFibre 0 iw rho [] es idx <-> z=Pt /\ indexValue iw rho es=idx.
Proof.
  intros iw rho es idx z;rewrite ctorFibre_members;split.
  - intros[xs[hf[hi hz]]];destruct xs;[auto|contradiction].
  - intros[hz hi];exists[];split;[exact I|split;[exact hi|exact hz]].
Qed.
(** Regression property for genuinely indexed propositions: the proof
    value is squashed, but its singleton Type index remains injective. *)
Theorem prop_single_index : forall iw rho a,iw<>0 ->
  (Pt ∈ ctorFibre 0 iw rho [] [EBVar 0] (TT.mkTower C M [a]) <-> rho 0=a).
Proof.
  intros[|iw]rho a hi;[contradiction|rewrite ctorFibre_prop_nil;unfold indexValue;cbn[map interp TT.tupW]].
  split.
  - intros[_ he];apply(TT.mkTower_inj C M H)in he;inversion he;reflexivity.
  - intro he;split;[reflexivity|rewrite he;reflexivity].
Qed.
Theorem ctorFibre_mono : forall fs es w iw r,
  HM.TeleMonoOn cval env phi r fs -> Forall (HM.ConstOn cval env phi (HM.underTele cval env phi r fs)) es ->
  forall rho rho', r rho rho' -> forall idx,
    F.Subset C (ctorFibre w iw rho fs es idx) (ctorFibre w iw rho' fs es idx).
Proof.
  intros fs es w iw r hm he rho rho' hr idx; apply fieldTower_mono with (r:=r); [exact hm| |exact hr].
  intros s s' hs hq; unfold indexValue in *.
  assert (heq : map (interp cval env phi s) es = map (interp cval env phi s') es).
  { apply map_ext_in; intros e hin; rewrite Forall_forall in he; exact (he e hin s s' hs). }
  rewrite <- heq; exact hq.
Qed.
Definition sumFibre w iw rho fss ess idx j := match nth_error fss j with
  | Some fs => ctorFibre w iw rho fs (nth j ess []) idx | None => E end.
Definition blockFibre w iw rho fss ess idx := TS.sumSet C M w (sumFibre w iw rho fss ess idx).
Definition injection w j xs := match w with
  | 0 => Pt | S _ => TS.inj C M j (TT.mkTower C M (xs++[Pt])) end.
Theorem blockFibre_members : forall w iw rho fss ess idx z,
  z ∈ blockFibre w iw rho fss ess idx <-> exists j fs xs,
    nth_error fss j = Some fs /\ HM.SpineFit cval env phi rho fs xs /\
    indexValue iw (HM.consList xs rho) (nth j ess []) = idx /\ z = injection w j xs.
Proof.
  intros [|w] iw rho fss ess idx z; split.
  - intro hz; apply (TS.sumSet_zero_elim C M H) in hz as [hz [j [a ha]]].
    unfold sumFibre in ha; destruct (nth_error fss j) as [fs|] eqn:hfs; [|exfalso; exact (P.not_mem_empty M H a ha)].
    apply ctorFibre_members in ha as [xs [hf [hi he]]]; exists j,fs,xs; auto.
  - intros [j [fs [xs [hfs [hf [hi hz]]]]]]; subst z; unfold injection,blockFibre.
    apply (TS.pt_mem_sumSet_zero C M H _ j (TT.tupW C M 0 (xs++[Pt]))).
    unfold sumFibre; rewrite hfs; apply ctorFibre_members; exists xs; auto.
  - intro hz; apply (TS.sumSet_elim C M H (S w) _ z ltac:(discriminate)) in hz as [j [a [ha hz]]].
    unfold sumFibre in ha; destruct (nth_error fss j) as [fs|] eqn:hfs; [|exfalso; exact (P.not_mem_empty M H a ha)].
    apply ctorFibre_members in ha as [xs [hf [hi he]]]; exists j,fs,xs; repeat split; auto.
    rewrite hz,he; reflexivity.
  - intros [j [fs [xs [hfs [hf [hi hz]]]]]]; subst z; unfold injection,blockFibre.
    apply (TS.inj_mem C M H); [discriminate|]. unfold sumFibre; rewrite hfs.
    apply ctorFibre_members; exists xs; auto.
Qed.
Lemma blockFibre_strictU : forall w iw rho fss ess idx,
  (forall fs, In fs fss -> w <> 0 -> TT.BoundS C M w (TT.teleOfFields C M H cval env phi rho fs)) ->
  blockFibre w iw rho fss ess idx ∈ F.strictU C M w.
Proof.
  intros [|w] iw rho fss ess idx hb; [apply (TS.sumSet_zero_mem_prop C M H)|].
  apply (F.mem_strictU_pos C M H); [discriminate|split; [|apply (TS.strict_sumSet C M H); discriminate]].
  apply (@mem_univ_of_mem_typeU V ST (S w)); apply (TS.sumSet_mem_typeU C M H); [discriminate|].
  intros j; unfold sumFibre; destruct (nth_error fss j) as [fs|] eqn:hfs.
  - apply fieldTower_type; apply hb; eapply nth_error_In; exact hfs.
  - apply (F.strictU_subset_typeU C M H); apply (F.empty_mem_strictU C M H).
Qed.
Theorem blockFibre_mono : forall w iw r fss ess,
  (forall j fs, nth_error fss j = Some fs -> HM.TeleMonoOn cval env phi r fs /\
    Forall (HM.ConstOn cval env phi (HM.underTele cval env phi r fs)) (nth j ess [])) ->
  forall rho rho', r rho rho' -> forall idx,
    F.Subset C (blockFibre w iw rho fss ess idx) (blockFibre w iw rho' fss ess idx).
Proof.
  intros w iw r fss ess hfields rho rho' hr idx z hz.
  apply blockFibre_members in hz as [j [fs [xs [hfs [hf [hi hz]]]]]].
  apply blockFibre_members; exists j,fs,xs; split; [exact hfs|].
  destruct (hfields j fs hfs) as [hm he]. split; [eapply HM.spineFit_mono; eauto|split; [|exact hz]].
  assert (hrel : HM.underTele cval env phi r fs (HM.consList xs rho) (HM.consList xs rho')) by (eapply HM.underTele_consList; eauto).
  unfold indexValue in *; assert (hmap : map (interp cval env phi (HM.consList xs rho)) (nth j ess []) =
    map (interp cval env phi (HM.consList xs rho')) (nth j ess [])).
  { apply map_ext_in; intros e hin; rewrite Forall_forall in he; exact (he e hin _ _ hrel). }
  rewrite <- hmap; exact hi.
Qed.

Section Block.
Variables (w k : nat) (indexLevel : nat -> nat) (indices : nat -> V) (frame : (nat -> V) -> nat -> V)
  (fields results : nat -> list (list Expr)).
Definition operator (x : nat -> V) m := F.famOf C M
  (fun idx => blockFibre w (indexLevel m) (frame x) (fields m) (results m) idx) (indices m).
Definition carrier := T.lfpTuple C M w k indices operator.
Lemma operator_fibre : forall x m idx, idx ∈ indices m ->
  P.app C M (operator x m) idx = blockFibre w (indexLevel m) (frame x) (fields m) (results m) idx.
Proof. intros; apply (F.app_famOf C M H); assumption. Qed.
Lemma operator_maps :
  (forall x, T.InTupleSpace C M w k indices x -> forall m, m < k -> forall fs, In fs (fields m) ->
    w <> 0 -> TT.BoundS C M w (TT.teleOfFields C M H cval env phi (frame x) fs)) ->
  T.MapsTuple C M w k indices operator.
Proof.
  intros hb x hx m hm; apply (F.famOf_mem C M H); intros idx hi.
  apply blockFibre_strictU; intros fs hfs hw; exact (hb x hx m hm fs hfs hw).
Qed.
Lemma operator_mono :
  (forall x y, T.InTupleSpace C M w k indices x -> T.InTupleSpace C M w k indices y ->
    T.TupleLe C M k indices x y -> forall m, m < k ->
    exists r, r (frame x) (frame y) /\ forall j fs, nth_error (fields m) j = Some fs ->
      HM.TeleMonoOn cval env phi r fs /\
      Forall (HM.ConstOn cval env phi (HM.underTele cval env phi r fs)) (nth j (results m) [])) ->
  T.MonoTuple C M w k indices operator.
Proof.
  intros hp x y hx hy hxy m hm idx hi; rewrite !operator_fibre by exact hi.
  destruct (hp x y hx hy hxy m hm) as [r [hr hfields]]; eapply blockFibre_mono; eauto.
Qed.
(** Once the semantic positivity/accessibility stages establish their own
    premises, constructor introduction is a theorem of the built operator. *)
Theorem constructor_mem_carrier :
  (exists l, T.IsClosedTuple C M w k indices operator l) ->
  T.MonoTuple C M w k indices operator -> T.MapsTuple C M w k indices operator ->
  forall m idx j fs xs, m < k -> idx ∈ indices m -> nth_error (fields m) j = Some fs ->
  HM.SpineFit cval env phi (frame carrier) fs xs ->
  indexValue (indexLevel m) (HM.consList xs (frame carrier)) (nth j (results m) []) = idx ->
  injection w j xs ∈ P.app C M (carrier m) idx.
Proof.
  intros hc hm hp m idx j fs xs hmk hi hfs hfit hidx.
  unfold carrier; rewrite <- (T.app_lfpTuple_eq C M H w k indices operator hc hm hp m idx hmk hi).
  rewrite operator_fibre by exact hi; apply blockFibre_members; exists j,fs,xs; auto.
Qed.
End Block.
End Derived.
End IndexedConstructors.
Print Assumptions IndexedConstructors.blockFibre_members.
Print Assumptions IndexedConstructors.constructor_mem_carrier.
