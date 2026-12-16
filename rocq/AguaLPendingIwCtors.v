(** Both traversals use the same sequence of widths. The first enumerates
    the actual groups being installed. The second counts the original
    members after the pin guards have allocated their temporaries. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwDrivers AguaLPendingIwList
  AguaLPendingBlockPairing AguaLFrontIdGet AguaCheckerSourcePart005
  AguaLPendingIwMembers AguaLPendingIwFormer AguaLPendingIwPrelude AguaLPendingIwShape
  AguaLPendingIwCalls AguaLPendingIwSorts AguaLPendingIwGuard
  AguaLPendingBlockSites AguaLPendingBlockGen AguaLPendingBlockPins AguaLPendingIndBranch.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwDrivers AguaLPendingIwList
  AguaLPendingBlockPairing AguaLFrontIdGet
  AguaLPendingIwMembers AguaLPendingIwFormer
  AguaLPendingBlockSites AguaLPendingBlockGen AguaLPendingIndBranch.
Module AguaLPendingIwCtors.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Definition Owned m shape widths :=
  U shape + 9 <= top m /\
  Old m (cell m shape) (cell m (add shape (W 1))) widths.

Lemma extend m t shape widths :
  Grows m t -> Owned m shape widths -> Owned t shape widths.
Proof.
  intros [Bound Same] [Fits Rows]. pose proof (top_bound m).
  split; [lia|].
  rewrite (Same shape ltac:(lia)), (Same (add shape (W 1)) ltac:(rewrite offset by lia; lia)).
  exact (AguaLPendingIwMembers.keep _ _ _ _ _ (conj Bound Same) Rows).
Qed.

Lemma flattened_rows fuel shape nf nr src n m nc widths :
  Owned m shape widths -> AguaLPendingBlockPins.Flatten fuel shape nf nr src n m nc ->
  U nc = total widths.
Proof.
  intros Stored Event.
  destruct (original _ _ _ _ _ _ _ _ Event) as (others & SeenRows & Width).
  destruct SeenRows as (j & fields & data & _ & Split & _ & _ &
    ptr & count & Ptr & Count & Other).
  destruct (extend _ _ _ _
    (AguaLPendingIwCalls.run_grows "block_split" _ _ _ _ _ eq_refl Split) Stored)
    as [_ Rows].
  unfold cell in Rows.
  rewrite (front_id_ld64 _ _ _ _ Ptr), (front_id_ld64 _ _ _ _ Count) in Rows.
  rewrite (widths_unique _ _ _ _ _ Rows Other). exact Width.
Qed.

Lemma sample_width fuel src n pass shape v nested m nf nc nr nrT majorT majorR widths :
  RecSite fuel src n pass shape v nested m nf nc nr nrT majorT majorR ->
  Owned m shape widths -> U nc = total widths.
Proof.
  intros (k & a & b & c & d & classes & e & f & g & h &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gen).
  destruct Gen as (l & prepared & ready & majors & num & temp & next & clear & final &
    _ & _ & Stage & _).
  destruct Stage as (j & pins & after & mid & endLocals & _ & _ & Sample & _).
  intros Stored.
  destruct (AguaLPendingIwGuard.samples _ _ _ _ _ _ _ _ Sample)
    as (depth & fifth & Grow & Guard).
  exact (flattened_rows _ _ _ _ _ _ _ _ _ (extend _ _ _ _ Grow Stored) Guard).
Qed.

Lemma forwarded_rows m t original pass shape widths :
  U original + 9 <= top m ->
  Old m (cell m original) (cell m (add original (W 1))) widths ->
  Forwarded m original t pass ->
  ld64 t (tier0 200) (add pass (W 3)) = Ok shape ->
  Owned t shape widths.
Proof.
  intros Bound Rows [_ Move] Read. unfold cell in Move.
  rewrite (front_id_ld64 _ _ _ _ Read) in Move.
  destruct Move as (Size & Count & Pointer & Grow). split; [exact Size|].
  unfold cell in Pointer, Count |- *. rewrite (Pointer Bound), (Count Bound).
  exact (AguaLPendingIwMembers.keep _ _ _ _ _ Grow Rows).
Qed.

Theorem tail_width fuel src n pass t ctors nf nc nr nrT majorT majorR original m :
  U original + 9 <= top m -> Present m original ->
  Forwarded m original t pass -> Carried m original t pass ->
  TailSite fuel src n pass t ctors nf nc nr nrT majorT majorR ->
  ctors = U nc.
Proof.
  intros Bound [widths Rows] Move (Base & Len & Carry)
    (k & v & shape & a & b & c & d & idx & sorted & np & groups & ng &
      pushed & next & flush & clean & p0 & p1 & nested & ready &
      _ & _ & Read & _ & _ & _ & _ & Sorts & _ & Ptr & Count & Push & Visits &
      Flush & _ & _ & Nest & Rec).
  pose proof (AguaLPendingIwSorts.sorts _ _ _ _ _ _ _ _ _ _ Sorts) as Sort.
  pose proof (AguaLPendingIwList.keep _ _ _ _ _ Sort (Carry Bound widths Rows)) as Vector0.
  rewrite <- (proj2 Sort _ Base), <- (proj2 Sort _ Len) in Vector0.
  unfold cell in Vector0. rewrite (front_id_ld64 _ _ _ _ Ptr),
    (front_id_ld64 _ _ _ _ Count) in Vector0.
  pose proof (paired _ _ _ _ _ _ _ _ _ Visits widths
    (AguaLPendingIwList.matches _ _ _ _ _ _ _ Vector0)) as GroupCount.
  assert (Grow : Grows t ready).
  { exact (chain _ _ _ Sort
      (chain _ _ _ (quiet_run "cons_block_ctors" _ _ _ _ _ eq_refl Push)
        (chain _ _ _ (quiet_run "flush_caches" _ _ _ _ _ eq_refl Flush)
                     (quiet_run "block_nested_bit" _ _ _ _ _ eq_refl Nest)))). }
  rewrite <- GroupCount. symmetry.
  exact (sample_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rec
    (extend _ _ _ _ Grow (forwarded_rows _ _ _ _ _ _ Bound Rows Move Read))).
Qed.

Theorem reached_ctors fuel v src n p before shape m forms ctors nf nc nr nrT majorT majorR :
  Reached fuel src n p before shape m ->
  Sites fuel v src n shape m forms ctors nf nc nr nrT majorT majorR ->
  ctors = U nc.
Proof.
  intros Path (k & caps & m1 & names & m2 & members & m3 & first & m4 & second & m5 &
    flush & m6 & raw & m7 & result & m8 &
    _ & Caps & Names & Members & First & Second & Flush & Raw & [Pass _] & Tail).
  assert (Runs : AguaLPendingIwPrelude.Steps k shape m m7).
  { exists caps,m1,names,m2,members,m3,first,m4,second,m5,flush,m6,raw.
    exact (conj Caps (conj Names (conj Members (conj First (conj Second (conj Flush Raw)))))). }
  destruct (AguaLPendingIwShape.at_site _ _ _ _ _ _ _ Path) as [Bound Rows].
  pose proof (proj1 (AguaLPendingIwPrelude.steps _ _ _ _ Rows Runs)) as Next.
  pose proof (AguaLPendingIwPrelude.present _ _ _ _ _ _ _ _ _ Path Runs) as Before.
  destruct (transport _ _ _ _ _ _ _ Pass) as [Moved Fields].
  assert (Room : U shape + 9 <= top m7) by lia.
  exact (tail_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Room Before Moved Fields Tail).
Qed.

End AguaLPendingIwCtors.
Print Assumptions AguaLPendingIwCtors.flattened_rows
  AguaLPendingIwCtors.tail_width
  AguaLPendingIwCtors.reached_ctors.
