(** The width invariant for the emitted memo table cannot rely on a
    denotation lemma for lv_sub_int: that lemma in turn consumes sort-key
    bounds. Parameterize the row invariant by a heap-independent payload
    predicate. Reuse all physical updates, branch guards, observable
    frames and nonaliasing facts from AguaLPendingMemoSort*. The proof
    structure follows its Rows, Rehash, Resize and Put modules. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLPendingMemoSortHits
  AguaLPendingMemoSortRows AguaLPendingMemoSortProgram AguaLPendingMemoSortRehash
  AguaLPendingMemoSortResize AguaLPendingMemoSortPut AguaLPendingMemoSortClear
  AguaLPendingMemoSortFrame AguaLProtectedControlCell AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLPendingMemoSortRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempMemoTable.
Local Notation P := AguaCheckerSourceProgram.
Local Notation S := AguaLPendingMemoSortHits.schema.
Module B := AguaLPendingMemoSortProgram.
Local Opaque AguaCheckerSourceProgram W U add mul ld64 run exec invoke set64 X64Words.eqb.

Definition Rows (source : word -> Prop) epoch m := forall j,
  U (cell m j 0) <= U epoch /\
  (cell m j 0 = epoch -> cell m j 2 = W 0 -> source (cell m j 3)).
Definition Table source m := Rows source (memoStamp S m) m.
Lemma same source m t :
  AguaLPendingMemoSortFrame.Fixed m t -> Table source m -> Table source t.
Proof.
  intros [Array Control] Before j.
  assert (Stamp : memoStamp S t = memoStamp S m).
  { unfold memoStamp. exact (f_equal (fun v => add v (W 1)) Control). }
  rewrite Stamp. unfold cell,readWord. rewrite Array. exact (Before j).
Qed.
Lemma reset source k values s replies t :
  invoke P (exec P k) "ilpl_clear" values s = Ok (replies,t) ->
  Table source (heap s) -> Table source (heap t).
Proof.
  intros Run Before j.
  destruct (AguaLPendingMemoSortClear.clear _ _ _ _ _ Run) as [Same More].
  assert (Upper : U (cell (heap t) j 0) < U (memoStamp S (heap t))).
  { unfold cell,readWord. rewrite Same. exact (Z.le_lt_trans _ _ _ (proj1 (Before j)) More). }
  split;[exact (Z.lt_le_incl _ _ Upper)|].
  intro Stamp. rewrite Stamp in Upper. exact (False_rect _ (Z.lt_irrefl _ Upper)).
Qed.
Lemma publish_header source stamp m t j a b :
  Rows source stamp m -> Three m t j stamp a b -> b <> W 0 -> Rows source stamp t.
Proof.
  intros Before Writes Positive i.
  rewrite (three _ _ _ _ _ _ i 0 Writes ltac:(lia)),
    (three _ _ _ _ _ _ i 2 Writes ltac:(lia)), (three _ _ _ _ _ _ i 3 Writes ltac:(lia)).
  destruct (X64Words.eqb (start j) (start i)); [|exact (Before i)].
  split;[apply Z.le_refl|]. intros _ Eq. contradiction (Positive Eq).
Qed.
Lemma install source stamp m t u j a b x :
  Rows source stamp m -> Three m u j stamp a b -> Put u t j 3 x ->
  (b = W 0 -> source x) -> Rows source stamp t.
Proof.
  intros Before Writes Final Read i.
  rewrite (write _ _ _ _ _ i 0 Final ltac:(lia) ltac:(lia)),
    (write _ _ _ _ _ i 2 Final ltac:(lia) ltac:(lia)), (write _ _ _ _ _ i 3 Final ltac:(lia) ltac:(lia)),
    (three _ _ _ _ _ _ i 0 Writes ltac:(lia)),
    (three _ _ _ _ _ _ i 2 Writes ltac:(lia)), (three _ _ _ _ _ _ i 3 Writes ltac:(lia)).
  destruct (X64Words.eqb (start j) (start i));[|exact (Before i)].
  split;[apply Z.le_refl|]. intros _. exact Read.
Qed.
Lemma replace source stamp m t j x :
  Rows source stamp m -> Put m t j 3 x -> source x -> Rows source stamp t.
Proof.
  intros Before Write Read i.
  rewrite (write _ _ _ _ _ i 0 Write ltac:(lia) ltac:(lia)),
    (write _ _ _ _ _ i 2 Write ltac:(lia) ltac:(lia)), (write _ _ _ _ _ i 3 Write ltac:(lia) ltac:(lia)).
  destruct (X64Words.eqb (start j) (start i));[|exact (Before i)].
  split;[exact (proj1 (Before i))|intros;exact Read].
Qed.

Module R.

Definition Ready source s := Rows source (locals s 6) (heap s).
Definition Stable source s t := AguaLPendingMemoSortRehash.Kept s t /\ Ready source t.
Lemma trans source s t u : AguaLPendingMemoSortRehash.Kept s t -> Stable source t u -> Stable source s u.
Proof.
  intros (X & Y & Z) [(A & D & E) After]. split;[|exact After].
  exact (conj (eq_trans A X) (conj (eq_trans D Y) (eq_trans E Z))).
Qed.
Lemma identity source s : Ready source s -> Stable source s s.
Proof. intros Before. split;[repeat split|exact Before]. Qed.
Lemma copy source k s t :
  B.runs k B.copy s t -> Ready source s ->
  cell (heap s) (locals s 3) 0 = locals s 6 -> Stable source s t.
Proof.
  intros Run Before Live. unfold B.copy in Run.
  destruct (B.seq _ _ _ _ _ Run) as (u1 & Read1 & Next1).
  destruct (B.assign _ _ _ _ _ Read1) as (a & _ & Last). subst u1.
  destruct (B.seq _ _ _ _ _ Next1) as (u2 & Read2 & Next2).
  destruct (B.assign _ _ _ _ _ Read2) as (b & Second & Last). subst u2.
  destruct (B.seq _ _ _ _ _ Next2) as (u3 & Read3 & Next3).
  destruct (B.assign _ _ _ _ _ Read3) as (x & Value & Last). subst u3.
  assert (Read : b = W 0 -> source x).
  { intro Zero. change (ld64 (heap s) (tier0 53) (pos (locals s 3) 2) = Ok b) in Second.
    change (ld64 (heap s) (tier0 53) (pos (locals s 3) 3) = Ok x) in Value.
    rewrite <- (front_id_ld64 _ _ _ _ Value). apply (proj2 (Before (locals s 3)) Live).
    unfold cell. rewrite (front_id_ld64 _ _ _ _ Second). exact Zero. }
  destruct (B.seq _ _ _ _ _ Next3) as (u & Search & Next4).
  destruct (B.search _ _ _ Search) as [Same Keep].
  destruct (B.seq _ _ _ _ _ Next4) as (v & Stamp & Next5).
  destruct (AguaLPendingMemoSortRehash.write _ _ _ _ _ (locals u 4) 0 (locals u 6) Stamp
    ltac:(rewrite base;reflexivity) eq_refl) as [V0 A].
  destruct (B.seq _ _ _ _ _ Next5) as (w & Key1 & Next6).
  destruct (AguaLPendingMemoSortRehash.write _ _ _ _ _ (locals v 4) 1 (locals v 10) Key1 eq_refl eq_refl) as [V1 D].
  destruct (B.seq _ _ _ _ _ Next6) as (y & Key2 & Next7).
  destruct (AguaLPendingMemoSortRehash.write _ _ _ _ _ (locals w 4) 2 (locals w 11) Key2 eq_refl eq_refl) as [V2 E].
  destruct (B.seq _ _ _ _ _ Next7) as (z & Payload & Inc).
  destruct (AguaLPendingMemoSortRehash.write _ _ _ _ _ (locals y 4) 3 (locals y 12) Payload eq_refl eq_refl) as [V3 F].
  destruct (B.assign _ _ _ _ _ Inc) as (counter & _ & Last). subst t.
  rewrite V0 in D. rewrite V1,V0 in E. rewrite V2,V1,V0 in F.
  change (heap u = heap s) in Same. rewrite Same,(Keep 6%nat eq_refl) in A.
  rewrite (Keep 11%nat eq_refl) in E. rewrite (Keep 12%nat eq_refl) in F.
  assert (Result : Rows source (locals s 6) (heap z)).
  { refine (install source (locals s 6) (heap s) (heap z) (heap y) (locals u 4)
      (locals u 10) b x Before _ F Read).
    exists (heap v),(heap w). exact (conj A (conj D E)). }
  assert (K : AguaLPendingMemoSortRehash.Kept s (setLoc z 5 counter)).
  { unfold AguaLPendingMemoSortRehash.Kept. cbn [setLoc locals Nat.eqb]. rewrite V3,V2,V1,V0.
    exact (conj (Keep 6%nat eq_refl) (conj (Keep 8%nat eq_refl) (Keep 2%nat eq_refl))). }
  split;[exact K|]. unfold Ready. rewrite (proj1 K). exact Result.
Qed.
Lemma scan source k s t : B.runs k B.scan s t -> Ready source s -> Stable source s t.
Proof.
  intros Run Before. unfold B.scan in Run. destruct (B.seq _ _ _ _ _ Run) as (u & Select & Inc).
  assert (Middle : Stable source s u).
  { destruct (B.choose _ _ _ _ _ Select) as [[Test Work]|[_ Eq]].
    - exact (copy _ _ _ _ Work Before (AguaLPendingMemoSortRehash.live _ _ Test)).
    - subst u. exact (identity _ _ Before). }
  destruct (B.assign _ _ _ _ _ Inc) as (index & _ & Last). subst t. exact Middle.
Qed.
Lemma move source k s t : B.runs k B.move s t -> Ready source s -> Stable source s t.
Proof.
  revert s t. induction k as [|k IH];intros s t Run Before;
    unfold B.runs,B.move in Run;cbn [step] in Run;
    destruct (bind_ok Run) as [value [Test Result]];destruct value;
    [destruct (bind_ok Result) as [[flag u] [Body Rest]];
     pose proof (B.normal 0 B.scan s flag u eq_refl Body) as Eq;subst flag
    |injection Result as Last;subst t;exact (identity _ _ Before)
    |destruct (bind_ok Result) as [[flag u] [Body Rest]];
     pose proof (B.normal (Datatypes.S k) B.scan s flag u eq_refl Body) as Eq;subst flag
    |injection Result as Last;subst t;exact (identity _ _ Before)].
  - change (exec P 0 B.move u = Ok (Normal,t)) in Rest. rewrite exec_zero in Rest. discriminate.
  - change (exec P (Datatypes.S k) B.move u = Ok (Normal,t)) in Rest.
    rewrite exec_unroll in Rest. destruct (scan _ (Datatypes.S k) s u Body Before) as [Keep Rows].
    exact (trans _ _ _ _ Keep (IH u t Rest Rows)).
Qed.
End R.

Module D.
Lemma transport source epoch m t :
  Rows source epoch m -> words t (tier0 53) = words m (tier0 53) -> Rows source epoch t.
Proof.
  intros Before Same i. unfold cell,readWord. rewrite Same. exact (Before i).
Qed.
Lemma publish source k s t :
  B.runs k B.publish s t -> R.Ready source s -> locals s 8 <> W 0 -> R.Stable source s t.
Proof.
  intros Run Before Positive. unfold B.publish in Run.
  destruct (B.seq _ _ _ _ _ Run) as (u & W0 & Next0).
  destruct (AguaLPendingMemoSortRehash.write _ _ _ _ _ (W 0) 0 (locals s 6) W0
    ltac:(rewrite header by lia;reflexivity) eq_refl) as [U0 First].
  destruct (B.seq _ _ _ _ _ Next0) as (v & W1 & Next1).
  destruct (AguaLPendingMemoSortRehash.write _ _ _ _ _ (W 0) 1 (locals u 7) W1
    ltac:(rewrite header by lia;reflexivity) eq_refl) as [U1 Second].
  destruct (B.seq _ _ _ _ _ Next1) as (w & W2 & Next2).
  destruct (AguaLPendingMemoSortRehash.write _ _ _ _ _ (W 0) 2 (locals v 8) W2
    ltac:(rewrite header by lia;reflexivity) eq_refl) as [U2 Third].
  rewrite U1,U0 in Third.
  assert (Fields : Rows source (locals s 6) (heap w)).
  { refine (publish_header _ _ _ _ (W 0) (locals u 7) _ Before _ Positive).
    exists (heap u),(heap v). exact (conj First (conj Second Third)). }
  destruct (B.seq _ _ _ _ _ Next2) as (c & Control & Next3).
  destruct (AguaLPendingMemoSortResize.unchanged _ _ _ _ Control) as [Loc Mem].
  destruct (B.seq _ _ _ _ _ Next3) as (a & A & Next4).
  destruct (B.assign _ _ _ _ _ A) as (x & _ & Eq). subst a.
  destruct (B.seq _ _ _ _ _ Next4) as (b & D & Search).
  destruct (B.assign _ _ _ _ _ D) as (y & _ & Eq). subst b.
  destruct (B.search _ _ _ Search) as [Same Keep].
  assert (K : AguaLPendingMemoSortRehash.Kept s t).
  { unfold AguaLPendingMemoSortRehash.Kept. rewrite (Keep 6%nat eq_refl),(Keep 8%nat eq_refl),(Keep 2%nat eq_refl).
    cbn [setLoc locals Nat.eqb]. rewrite Loc,U2,U1,U0. repeat split. }
  split;[exact K|]. unfold R.Ready. rewrite (proj1 K).
  refine (transport _ _ _ (heap t) Fields _). rewrite Same. exact Mem.
Qed.

Lemma reserve source k s t :
  B.runs k B.reserve s t -> R.Ready source s ->
  R.Ready source t /\ locals t 6 = locals s 6 /\ locals t 2 = locals s 2.
Proof.
  intros Run Before. unfold B.reserve in Run.
  destruct (B.choose _ _ _ _ _ Run) as [[_ Grow]|[_ Eq]];[|subst t;auto].
  unfold B.resize in Grow.
  destruct (B.seq _ _ _ _ _ Grow) as (a & A & N0).
  destruct (B.assign _ _ _ _ _ A) as (x & _ & Eq). subst a.
  destruct (B.seq _ _ _ _ _ N0) as (b & D & N1).
  destruct (B.assign _ _ _ _ _ D) as (y & _ & Eq). subst b.
  destruct (B.seq _ _ _ _ _ N1) as (c & E & N2).
  destruct (B.assign _ _ _ _ _ E) as (n & _ & Eq). subst c.
  destruct (B.seq _ _ _ _ _ N2) as (d & Nonempty & N3).
  destruct (B.guard _ _ _ _ _ Nonempty) as [Nonzero Eq]. subst d.
  change (Ok (X64Words.eqb n (W 0)) = Ok false) in Nonzero. injection Nonzero as Ne.
  apply X64Words.eqb_false in Ne.
  destruct (B.seq _ _ _ _ _ N3) as (e & Bounds & N4).
  destruct (B.guard _ _ _ _ _ Bounds) as [_ Eq]. subst e.
  destruct (B.seq _ _ _ _ _ N4) as (f & Reset & N5).
  destruct (B.assign _ _ _ _ _ Reset) as (z & _ & Eq). subst f.
  destruct (B.seq _ _ _ _ _ N5) as (u & Move & Publish).
  destruct (R.move source _ _ _ Move Before) as [(Epoch & Count & Kept) Middle].
  assert (Large : locals u 8 <> W 0) by (rewrite Count;exact Ne).
  destruct (publish _ _ _ _ Publish Middle Large) as [(Final & _ & Value) End].
  exact (conj End (conj (eq_trans Final Epoch) (eq_trans Value Kept))).
Qed.
End D.

Definition Pending source stamp t := forall m,
  Put (heap t) m (locals t 4) 3 (locals t 2) -> Rows source stamp m.
Lemma insert source k s t :
  B.runs k B.insert s t -> R.Ready source s -> source (locals s 2) ->
  Pending source (locals s 6) t.
Proof.
  intros Run Before Read m Final. unfold B.insert in Run.
  destruct (B.seq _ _ _ _ _ Run) as (a & Base & N0).
  destruct (B.assign _ _ _ _ _ Base) as (index & I & Eq).
  change (Ok (start (locals s 4)) = Ok index) in I. injection I as Same. subst index a.
  destruct (B.seq _ _ _ _ _ N0) as (v & Stamp & N1).
  destruct (AguaLPendingMemoSortRehash.write _ _ _ _ _ (locals s 4) 0 (locals s 6) Stamp
    ltac:(rewrite base;reflexivity) eq_refl) as [V0 First].
  destruct (B.seq _ _ _ _ _ N1) as (w & Key1 & N2).
  destruct (AguaLPendingMemoSortRehash.write _ _ _ _ _ (locals s 4) 1 (locals v 0) Key1
    ltac:(cbn [evalE evalBin bind];rewrite V0;reflexivity) eq_refl) as [V1 Second].
  destruct (B.seq _ _ _ _ _ N2) as (y & Key2 & Inc).
  destruct (AguaLPendingMemoSortRehash.write _ _ _ _ _ (locals s 4) 2 (locals w 1) Key2
    ltac:(cbn [evalE evalBin bind];rewrite V1,V0;reflexivity) eq_refl) as [V2 Third].
  destruct (AguaLPendingMemoSortResize.unchanged _ _ _ _ Inc) as [V3 Mem].
  rewrite V3,V2,V1,V0 in Final.
  assert (Writes : Three (heap s) (heap y) (locals s 4) (locals s 6) (locals v 0) (locals w 1)).
  { exists (heap v),(heap w). exact (conj First (conj Second Third)). }
  change (Put (heap t) m (locals s 4) 3 (locals s 2)) in Final.
  intros i. pose proof (write _ _ _ _ _ i 0 Final ltac:(lia) ltac:(lia)) as StampOut.
  pose proof (write _ _ _ _ _ i 2 Final ltac:(lia) ltac:(lia)) as KeyOut.
  pose proof (write _ _ _ _ _ i 3 Final ltac:(lia) ltac:(lia)) as ValueOut.
  rewrite StampOut,KeyOut,ValueOut.
  assert (Same : forall n, cell (heap t) i n = cell (heap y) i n).
  { intros n. unfold cell,readWord. rewrite Mem. reflexivity. }
  rewrite !Same.
  rewrite (three _ _ _ _ _ _ i 0 Writes ltac:(lia)),
    (three _ _ _ _ _ _ i 2 Writes ltac:(lia)), (three _ _ _ _ _ _ i 3 Writes ltac:(lia)).
  destruct (X64Words.eqb (start (locals s 4)) (start i));[|exact (Before i)].
  split;[apply Z.le_refl|intros;exact Read].
Qed.

Lemma prepare source k s t : B.runs k B.prepare s t ->
  Table source (heap s) -> source (locals s 2) ->
  Pending source (memoStamp S (heap s)) t.
Proof.
  intros Run Before Read. unfold B.prepare in Run.
  destruct (B.seq _ _ _ _ _ Run) as (u & Count & N0).
  destruct (B.assign _ _ _ _ _ Count) as (n & _ & Eq). subst u.
  destruct (B.seq _ _ _ _ _ N0) as (v & Get & N1).
  destruct (B.assign _ _ _ _ _ Get) as (stamp & Raw & Eq). subst v.
  assert (Epoch : stamp = memoStamp S (heap s)).
  { change (bind (ld64 (heap s) (tier0 1) (W 56)) (fun x => Ok (add x (W 1))) = Ok stamp) in Raw.
    destruct (bind_ok Raw) as (x & Load & End). injection End as Same. subst stamp.
    unfold memoStamp. cbn [AguaLPendingMemoSortHits.schema memoControl].
    rewrite (front_id_ld64 _ _ _ _ Load). reflexivity. }
  destruct (B.seq _ _ _ _ _ N1) as (w & Region & N2).
  destruct (B.read_region _ _ _ Region) as [Mem Keep].
  assert (Stamp : locals w 6 = memoStamp S (heap s)) by (rewrite (Keep 6%nat eq_refl);exact Epoch).
  assert (Ready : R.Ready source w) by (unfold R.Ready;rewrite Stamp,Mem;exact Before).
  destruct (B.seq _ _ _ _ _ N2) as (y & Reserve & Insert).
  destruct (D.reserve _ _ _ _ Reserve Ready) as (After & Same & Value).
  rewrite <- Stamp,<- Same. apply (insert _ _ _ _ Insert After).
  rewrite Value,(Keep 2%nat eq_refl). exact Read.
Qed.
Lemma body source k s r t : step P (exec P k) B.put s = Ok (r,t) ->
  Table source (heap s) -> source (locals s 2) ->
  Rows source (memoStamp S (heap s)) (heap t).
Proof.
  intros Run Before Read. cbn [B.put step] in Run.
  destruct (bind_ok Run) as [[flag u] [Prefix Rest]].
  pose proof (B.normal k B.before _ _ _ eq_refl Prefix) as Eq. subst flag.
  pose proof (AguaLPendingMemoSortPut.save k u r t Rest) as Write.
  change (B.runs k B.before s u) in Prefix. unfold B.before in Prefix.
  destruct (B.choose _ _ _ _ _ Prefix) as [[_ Insert]|[_ Same]].
  - exact (prepare _ _ _ _ Insert Before Read _ Write).
  - subst u. exact (replace _ _ _ _ _ _ Before Write Read).
Qed.
Theorem put source k values s replies t :
  invoke P (exec P k) "ilpl_put" values s = Ok (replies,t) ->
  Table source (heap s) -> source (localsInit values 2) ->
  Table source (heap t).
Proof.
  intros Run Before Read.
  pose proof (AguaLProtectedControlCell.call_control_preserved (W 56) AguaLPendingMemoSortPut.only P k "ilpl_put" _ _ _ _
    AguaLPendingMemoSortPut.ctl eq_refl Run) as Control.
  assert (Stamp : memoStamp S (heap t) = memoStamp S (heap s)).
  { unfold memoStamp. exact (f_equal (fun v => add v (W 1)) Control). }
  destruct (@invoke_body _ _ _ _ _ _ _ _ B.code Run) as (flag & last & Exec & _ & End).
  destruct k as [|k];[rewrite exec_zero in Exec;discriminate|]. rewrite exec_unroll in Exec.
  unfold Table. rewrite Stamp,End.
  exact (body source k (State (heap s) (localsInit values)) flag last Exec Before Read).
Qed.
End AguaLPendingTempMemoTable.
Print Assumptions AguaLPendingTempMemoTable.put.
