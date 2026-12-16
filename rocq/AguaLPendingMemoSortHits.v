(** A successful sl_memo hit goes through the real stamped probe.
    Its second key is zero. Even if a slot computation wrapped around
    to the header, a match there would force an empty probe region. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoFindFunction AguaLArenaMemoProbe AguaLArenaMemoProbeHit
  AguaLPendingLqPath AguaLPendingWorkerGraphEffects AguaLPendingPinReadLevel
  AguaCheckerSourceProgram AguaCheckerSourcePart022 AguaCheckerSourcePart047.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLArenaMemory AguaLFrontIdGet AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoFindFunction AguaLArenaMemoProbe AguaLArenaMemoProbeHit
  AguaLPendingLqPath AguaLPendingWorkerGraphEffects.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortHits.
Local Notation P := AguaCheckerSourceProgram.
Definition schema := MemoSchema 53 (W 56).
Definition payload := Ld64 53 (Binary BAdd (Binary BMul (Var 6) (Const (W 4))) (Const (W 3))).
Definition address s := add (mul (locals s 6) (W 4)) (W 3).
Definition Hits root fuel args initial := forall k s x,
  Reach root fuel args initial "sl_memo" (Datatypes.S k) (Return [payload]) s ->
  ld64 (heap s) (tier0 53) (address s) = Ok x -> Readable (heap s) x.
Definition Cells source m := forall slot, mul slot (W 4) <> W 0 ->
  U (memoSlotStamp schema m slot) <= U (memoStamp schema m) /\
  (memoSlotStamp schema m slot = memoStamp schema m ->
   memoKey2 schema m slot = W 0 -> Readable source (memoValue schema m slot)).
Definition Cache m := Cells m m.
Definition Live m slot :=
  mul slot (W 4) <> W 0 /\ memoSlotStamp schema m slot = memoStamp schema m /\
  memoKey2 schema m slot = W 0.
Lemma find_code : lookup P "ilpl_find" = Some (exactMemoFind schema).
Proof. change (lookup P "ilpl_find" = Some AguaCheckerSourceFn0719). reflexivity. Qed.
Lemma code : lookup P "sl_memo" = Some AguaCheckerSourceFn1515.
Proof. reflexivity. Qed.
Lemma zero : U (W 0) = 0. Proof. reflexivity. Qed.
Lemma second : add (W 0) (W 2) = W 2. Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add mul ld64 run exec invoke X64Words.eqb.
Lemma probe m key slot steps :
  memoFindModel schema m key (W 0) = [W 1;slot;steps] ->
  Live m slot /\ memoKey1 schema m slot = key.
Proof.
  intro Hit. assert (Size : 0 < U (memoCount schema m)).
  { pose proof (U_range (memoCount schema m)).
    destruct (Z.eq_dec (U (memoCount schema m)) 0) as [Zero|Nonzero]; [|lia].
    unfold memoFindModel in Hit. rewrite memo_probe_full in Hit; [discriminate|].
    rewrite Zero. exact (proj1 (U_range _)). }
  unfold memoFindModel in Hit.
  destruct (memo_probe_hit (words m (tier0 (memoArray schema))) key (W 0) (memoStamp schema m)
    (memoBase schema m) (memoCount schema m) (memoHome key (W 0) (memoCount schema m)) (W 0)
    slot steps (memo_home_bounded _ _ _ Size) Hit)
    as (j & Inside & Slot & Depth & Stamp & Key1 & Key2).
  subst slot. unfold memoProbeWord in Stamp. rewrite add_zero in Stamp.
  set (slot := add (memoBase schema m) j) in *.
  change (memoSlotStamp schema m slot = memoStamp schema m) in Stamp.
  change (memoKey2 schema m slot = W 0) in Key2.
  split;[|exact Key1]. split;[|exact (conj Stamp Key2)]. intro Alias.
  unfold memoSlotStamp in Stamp. rewrite Alias in Stamp.
  unfold memoKey2 in Key2. rewrite Alias,second in Key2.
  unfold memoCount in Size. rewrite Stamp,X64Words.eqb_refl in Size.
  change (0 < U (readWord m (tier0 (memoArray schema)) (W 2))) in Size.
  rewrite Key2,zero in Size. lia.
Qed.

Definition find := Call [5%nat;6%nat;7%nat] "ilpl_find" [Var 0;Const (W 0)].
Definition test := Compare Ne (Var 5) (Const (W 0)).
Lemma selected k s t :
  step P (exec P k) find s = Ok (Normal,t) ->
  evalC test t = Ok true ->
  heap t = heap s /\ Live (heap s) (locals t 6) /\
    memoKey1 schema (heap s) (locals t 6) = locals s 0.
Proof.
  intros Run Guard. unfold find in Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (xs & vs & u & Args & Call & Last).
  change (Ok [locals s 0;W 0] = Ok xs) in Args. injection Args as Eq. subst xs.
  destruct (memo_find_invoke P "ilpl_find" schema k s _ _ vs u find_code Call)
    as (Model & Same & Nonempty). subst u t vs.
  unfold memoFindModel in Nonempty,Guard |- *.
  destruct (memo_probe_outcome (words (heap s) (tier0 (memoArray schema))) (locals s 0) (W 0)
    (memoStamp schema (heap s)) (memoBase schema (heap s)) (memoCount schema (heap s))
    (memoHome (locals s 0) (W 0) (memoCount schema (heap s))) (W 0))
    as [Empty|(slot & steps & [Miss|Hit])].
  - contradiction (Nonempty Empty).
  - rewrite Miss in Guard.
    change (Ok (negb (X64Words.eqb (W 0) (W 0))) = Ok true) in Guard.
    rewrite X64Words.eqb_refl in Guard. discriminate.
  - rewrite Hit. exact (conj eq_refl (probe (heap s) (locals s 0) slot steps Hit)).
Qed.
Lemma hit k s t x : Cache (heap s) ->
  step P (exec P k) find s = Ok (Normal,t) -> evalC test t = Ok true ->
  ld64 (heap t) (tier0 53) (address t) = Ok x -> Readable (heap t) x.
Proof.
  intros Before Run Guard Load.
  destruct (selected _ _ _ Run Guard) as (Same & [Outside [Stamp Key]] & _).
  rewrite <- (front_id_ld64 _ _ _ _ Load),Same.
  exact (proj2 (Before _ Outside) Stamp Key).
Qed.
End AguaLPendingMemoSortHits.
Print Assumptions AguaLPendingMemoSortHits.hit.
