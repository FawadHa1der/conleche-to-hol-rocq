(** Actual ilpl_put invocation, including the unconditional final
    payload write after both the found and not-found branches. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortHits AguaLPendingMemoSortRows AguaLPendingMemoSortProgram
  AguaLPendingMemoSortRehash AguaLPendingMemoSortResize AguaLProtectedControlCell AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLPendingWorkerGraphEffects
  AguaLPendingMemoSortRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortPut.
Local Notation P := AguaCheckerSourceProgram.
Local Notation S := AguaLPendingMemoSortHits.schema.
Module B := AguaLPendingMemoSortProgram.
Module R := AguaLPendingMemoSortRehash.
Module D := AguaLPendingMemoSortResize.

Definition only f := String.eqb f "ilpl_put".
Lemma ctl : AguaLProtectedControlCell.ControlClosed (W 56) only P.
Proof.
  intros f fd Name Lookup. unfold only in Name. apply String.eqb_eq in Name.
  subst f. rewrite B.code in Lookup. injection Lookup as Eq. subst fd. reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram W U add mul ld64 run exec invoke set64 X64Words.eqb.
Definition Pending source stamp t := forall m,
  Put (heap t) m (locals t 4) 3 (locals t 2) -> Rows source stamp m.
Lemma insert source k s t :
  B.runs k B.insert s t -> R.Ready source s -> Readable source (locals s 2) ->
  Pending source (locals s 6) t.
Proof.
  intros Run Before Read m Final. unfold B.insert in Run.
  destruct (B.seq _ _ _ _ _ Run) as (a & Base & N0).
  destruct (B.assign _ _ _ _ _ Base) as (index & I & Eq).
  change (Ok (start (locals s 4)) = Ok index) in I. injection I as Same. subst index a.
  destruct (B.seq _ _ _ _ _ N0) as (v & Stamp & N1).
  destruct (R.write _ _ _ _ _ (locals s 4) 0 (locals s 6) Stamp
    ltac:(rewrite base;reflexivity) eq_refl) as [V0 First].
  destruct (B.seq _ _ _ _ _ N1) as (w & Key1 & N2).
  destruct (R.write _ _ _ _ _ (locals s 4) 1 (locals v 0) Key1
    ltac:(cbn [evalE evalBin bind];rewrite V0;reflexivity) eq_refl) as [V1 Second].
  destruct (B.seq _ _ _ _ _ N2) as (y & Key2 & Inc).
  destruct (R.write _ _ _ _ _ (locals s 4) 2 (locals w 1) Key2
    ltac:(cbn [evalE evalBin bind];rewrite V1,V0;reflexivity) eq_refl) as [V2 Third].
  destruct (D.unchanged _ _ _ _ Inc) as [V3 Mem].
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

Lemma prepare k s t : B.runs k B.prepare s t ->
  Table (heap s) -> Readable (heap s) (locals s 2) ->
  Pending (heap s) (memoStamp S (heap s)) t.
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
  assert (Ready : R.Ready (heap s) w) by (unfold R.Ready;rewrite Stamp,Mem;exact Before).
  destruct (B.seq _ _ _ _ _ N2) as (y & Reserve & Insert).
  destruct (D.reserve _ _ _ _ Reserve Ready) as (After & Same & Value).
  rewrite <- Stamp,<- Same. apply (insert _ _ _ _ Insert After).
  rewrite Value,(Keep 2%nat eq_refl). exact Read.
Qed.
Lemma save k s r t : step P (exec P k) B.save s = Ok (r,t) ->
  Put (heap s) (heap t) (locals s 4) 3 (locals s 2).
Proof.
  intro Run. cbn [B.save step evalArgs evalE evalBin bind] in Run.
  destruct (bound (add (mul (locals s 4) (W 4)) (W 3)) (words (heap s) (tier0 53))) eqn:Inside;
    cbn [bind] in Run;[|discriminate].
  injection Run as Eq Last. subst t. exact (conj eq_refl Inside).
Qed.
Lemma body k s r t : step P (exec P k) B.put s = Ok (r,t) ->
  Table (heap s) -> Readable (heap s) (locals s 2) ->
  Rows (heap s) (memoStamp S (heap s)) (heap t).
Proof.
  intros Run Before Read. cbn [B.put step] in Run.
  destruct (bind_ok Run) as [[flag u] [Prefix Rest]].
  pose proof (B.normal k B.before _ _ _ eq_refl Prefix) as Eq. subst flag.
  pose proof (save k u r t Rest) as Write.
  change (B.runs k B.before s u) in Prefix. unfold B.before in Prefix.
  destruct (B.choose _ _ _ _ _ Prefix) as [[_ Insert]|[_ Same]].
  - exact (prepare _ _ _ Insert Before Read _ Write).
  - subst u. exact (AguaLPendingMemoSortRows.replace _ _ _ _ _ _ Before Write Read).
Qed.
Theorem put k values s replies t :
  invoke P (exec P k) "ilpl_put" values s = Ok (replies,t) ->
  Table (heap s) -> Readable (heap s) (localsInit values 2) ->
  Grow (heap s) (heap t) -> Table (heap t).
Proof.
  intros Run Before Read More.
  pose proof (AguaLProtectedControlCell.call_control_preserved (W 56) only P k "ilpl_put" _ _ _ _
    ctl eq_refl Run) as Control.
  assert (Stamp : memoStamp S (heap t) = memoStamp S (heap s)).
  { unfold memoStamp. exact (f_equal (fun v => add v (W 1)) Control). }
  destruct (@invoke_body _ _ _ _ _ _ _ _ B.code Run) as (flag & last & Exec & _ & End).
  destruct k as [|k];[rewrite exec_zero in Exec;discriminate|]. rewrite exec_unroll in Exec.
  refine (transfer _ _ _ More). rewrite Stamp,End.
  exact (body k (State (heap s) (localsInit values)) flag last Exec Before Read).
Qed.
End AguaLPendingMemoSortPut.
Print Assumptions AguaLPendingMemoSortPut.put.
