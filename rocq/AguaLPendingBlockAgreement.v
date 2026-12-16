(** The major count cannot change at the two reads in a successful
    block. The class pointer was produced by class_read_finish, retained
    by the pass at offset 14, and reloaded after index sort checking.
    The other three read agreements remain independent. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwPass AguaLPendingIwSorts AguaLPendingIwMonotone
  AguaLPendingBlockPrepare AguaLPendingBlockGen AguaLPendingBlockSites
  AguaLPendingBlockMajors AguaLPendingBlockFinal AguaLFrontIdGet.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwPass AguaLPendingIwMonotone
  AguaLPendingBlockPrepare AguaLPendingBlockGen AguaLPendingBlockSites
  AguaLPendingBlockFinal AguaLFrontIdGet.
Module AguaLPendingBlockAgreement.
Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul ld64 set64 bound
  middleCode append_code.

Lemma generation fuel v shape nested a b c d classes e f g h src n m
    nf nc nr nrT majorT majorR :
  U (add classes (W 3)) < top m ->
  Generation fuel v shape nested a b c d classes e f g h src n m nf nc nr nrT majorT majorR ->
  majorR = majorT.
Proof.
  intros Old Stage.
  destruct (AguaLPendingBlockMajors.major_or_unallocated fuel v shape nested a b c d classes
    e f g h src n m nf nc nr nrT majorT majorR Stage)
    as [Equal|(k & pins & after & mid & Pins & Middle & Late)]; [exact Equal|].
  pose proof (monotone "target_rec_pins" _ _ _ _ _ eq_refl Pins).
  pose proof (middle_bound _ _ _ Middle) as Bound. cbn [heap setLoc] in Bound. lia.
Qed.

Lemma rec_site fuel src n p shape v nested m nf nc nr nrT majorT majorR :
  Stored m p -> RecSite fuel src n p shape v nested m nf nc nr nrT majorT majorR ->
  majorR = majorT.
Proof.
  intros [_ Old] (k & a & b & c & d & classes & e & f & g & h &
     _ & _ & _ & _ & _ & Classes & _ & _ & _ & _ & Stage).
  unfold cell in Old. rewrite (front_id_ld64 _ _ _ _ Classes) in Old.
  exact (generation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Old Stage).
Qed.

Lemma tail_site fuel src n p m ctors nf nc nr nrT majorT majorR :
  Stored m p -> TailSite fuel src n p m ctors nf nc nr nrT majorT majorR ->
  majorR = majorT.
Proof.
  intros Old (k & v & shape & a & b & c & d & idx & sorted & np & groups & ng &
    pushed & next & flush & clean & p0 & p1 & nested & ready &
    _ & _ & _ & _ & _ & _ & _ & Sorts & _ & _ & _ & Push & _ & Flush & _ & _ & Nest & Rec).
  assert (Grow : Grows m ready).
  { exact (chain _ _ _ (AguaLPendingIwSorts.sorts _ _ _ _ _ _ _ _ _ _ Sorts)
      (chain _ _ _ (quiet_run "cons_block_ctors" _ _ _ _ _ eq_refl Push)
        (chain _ _ _ (quiet_run "flush_caches" _ _ _ _ _ eq_refl Flush)
                     (quiet_run "block_nested_bit" _ _ _ _ _ eq_refl Nest)))). }
  exact (rec_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ (carry _ _ _ Old Grow) Rec).
Qed.

Theorem majors fuel v src n shape m forms ctors nf nc nr nrT majorT majorR :
  Sites fuel v src n shape m forms ctors nf nc nr nrT majorT majorR ->
  majorR = majorT.
Proof.
  intros (k & caps & m1 & names & m2 & members & m3 & first & m4 & second & m5 &
    flush & m6 & raw & m7 & result & m8 &
    _ & _ & _ & _ & _ & _ & _ & _ & [Pass _] & Tail).
  exact (tail_site _ _ _ _ _ _ _ _ _ _ _ _ (pass _ _ _ _ _ _ _ Pass) Tail).
Qed.

Theorem layout fuel v src n shape m :
  (forall forms ctors nf nc nr nrT majorT majorR,
    Sites fuel v src n shape m forms ctors nf nc nr nrT majorT majorR ->
    forms = nf /\ ctors = U nc /\ nrT = nr) ->
  Layout fuel v src n shape m.
Proof.
  intros Other forms ctors nf nc nr nrT majorT majorR Points.
  destruct (Other _ _ _ _ _ _ _ _ Points) as (Types & Groups & Recursors).
  exact (conj Types (conj Groups (conj Recursors
    (majors _ _ _ _ _ _ _ _ _ _ _ _ _ _ Points)))).
Qed.

End AguaLPendingBlockAgreement.
Print Assumptions AguaLPendingBlockAgreement.majors AguaLPendingBlockAgreement.layout.
