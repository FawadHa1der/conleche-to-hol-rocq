(** The count read at the pin check is exactly the one consumed by
    class_rec_tys_ok. Track the original member table into the pass,
    then the nine-word shape through both generation subtraces. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwMembers AguaLPendingIwFormer AguaLPendingIwPrelude
  AguaLPendingIwShape AguaLPendingIwSorts AguaLPendingIwCtors
  AguaLPendingBlockSites AguaLPendingBlockGen AguaLPendingBlockPins AguaLPendingIndBranch
  AguaLPendingIwRecPins AguaLPendingIwRecMiddle.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwMembers AguaLPendingIwFormer AguaLPendingIwCtors
  AguaLPendingBlockSites AguaLPendingBlockGen AguaLPendingIndBranch.
Module AguaLPendingIwRecAgreement.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.

Lemma sample fuel src n pass shape v nested m nf nc nr nrT majorT majorR widths :
  RecSite fuel src n pass shape v nested m nf nc nr nrT majorT majorR ->
  Owned m shape widths -> nrT = nr.
Proof.
  intros (k & a & b & c & d & classes & e & f & g & h &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gen).
  destruct Gen as (l & prepared & ready & majors & num & temp & next & clear & final &
    _ & _ & Stage & _).
  destruct Stage as (j & pins & after & mid & endLocals & _ & Pins & Sample & Middle & Last & _).
  destruct Sample as (i & lps & first & names & second & aux & third & named & fourth &
    px & fifth & verdict & sixth & _ & First & _).
  intros [Bound Rows].
  pose proof (AguaLPendingIwRecPins.guard _ _ _ _ _ _ _ Pins Bound
    (ex_intro _ widths Rows)) as Guard.
  pose proof (AguaLPendingIwRecMiddle.middle _ _ _ _ Middle) as Grow.
  cbn [heap setLoc] in Grow. pose proof (top_bound m).
  exact (reads _ _ (add shape (W 3)) _ _ (chain _ _ _ Guard Grow)
    ltac:(rewrite offset by lia; lia) First Last).
Qed.

Lemma tail_count fuel src n pass t ctors nf nc nr nrT majorT majorR original m :
  U original + 9 <= top m -> Present m original ->
  Forwarded m original t pass ->
  TailSite fuel src n pass t ctors nf nc nr nrT majorT majorR ->
  nrT = nr.
Proof.
  intros Bound [widths Rows] Move
    (k & v & shape & a & b & c & d & idx & sorted & np & groups & ng &
      pushed & next & flush & clean & p0 & p1 & nested & ready &
      _ & _ & Read & _ & _ & _ & _ & Sorts & _ & _ & _ & Push & _ &
      Flush & _ & _ & Nest & Rec).
  pose proof (AguaLPendingIwSorts.sorts _ _ _ _ _ _ _ _ _ _ Sorts) as Sort.
  assert (Grow : Grows t ready).
  { exact (chain _ _ _ Sort
      (chain _ _ _ (quiet_run "cons_block_ctors" _ _ _ _ _ eq_refl Push)
        (chain _ _ _ (quiet_run "flush_caches" _ _ _ _ _ eq_refl Flush)
                     (quiet_run "block_nested_bit" _ _ _ _ _ eq_refl Nest)))). }
  exact (sample _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rec
    (extend _ _ _ _ Grow (forwarded_rows _ _ _ _ _ _ Bound Rows Move Read))).
Qed.

Theorem reached_recursors fuel v src n p before shape m forms ctors nf nc nr nrT majorT majorR :
  Reached fuel src n p before shape m ->
  Sites fuel v src n shape m forms ctors nf nc nr nrT majorT majorR ->
  nrT = nr.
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
  destruct (transport _ _ _ _ _ _ _ Pass) as [Moved _].
  assert (Room : U shape + 9 <= top m7) by lia.
  exact (tail_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ Room Before Moved Tail).
Qed.

End AguaLPendingIwRecAgreement.
Print Assumptions AguaLPendingIwRecAgreement.sample
  AguaLPendingIwRecAgreement.tail_count
  AguaLPendingIwRecAgreement.reached_recursors.
