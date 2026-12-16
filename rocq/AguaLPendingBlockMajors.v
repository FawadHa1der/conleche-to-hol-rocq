(** Recover both major-count reads from the same execution. The first
    read precedes class_rec_tys_ok. The temporary entries and cache
    flush finish before the later read. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwCalls AguaLPendingBlockPins AguaLFrontIdGet
  AguaLPendingBlockPrepare AguaLPendingBlockGen.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwCalls AguaLPendingBlockPins AguaLFrontIdGet
  AguaLPendingBlockPrepare AguaLPendingBlockGen.
Module AguaLPendingBlockMajors.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul ld64 set64 bound
  middleCode append_code.

Lemma finish_safe : fits finishCode = true.
Proof. reflexivity. Qed.

Lemma finish k s sig t :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) finishCode s = Ok (sig,t) ->
  Grows (heap s) (heap t).
Proof.
  exact (step_sound k (sound k) finishCode s sig t finish_safe).
Qed.

Lemma later k shape cvs n majors num v m temp next clear after :
  run AguaCheckerSourceProgram k "class_fe_r" [shape;cvs;n;majors;num;v] m = Ok (temp,next) ->
  run AguaCheckerSourceProgram k "flush_caches" [] next = Ok (clear,after) ->
  Grows m after.
Proof.
  intros Install Flush.
  exact (chain _ _ _ (run_grows "class_fe_r" k [shape;cvs;n;majors;num;v] _ _ _ eq_refl Install)
    (quiet_run "flush_caches" _ _ _ _ _ eq_refl Flush)).
Qed.

(** A separate observation for the former agreement. Its count is read
    after two guard calls. If the shape already exists, these calls cannot
    change that count. *)
Lemma former k shape src n m nf nc nr :
  Samples k shape src n m nf nc nr ->
  U (add shape (W 1)) < top m ->
  cell m (add shape (W 1)) = nf.
Proof.
  intros (fuel & lps & first & names & second & aux & third & named & fourth &
    pins & fifth & verdict & sixth & _ & _ & Lps & Names & Read & _) Old.
  pose proof (chain _ _ _ (run_grows "block_rec_lps_ok" fuel [shape] _ _ _ eq_refl Lps)
    (quiet_run "block_rec_names_unreserved" _ _ _ _ _ eq_refl Names)) as Grow.
  rewrite <- (proj2 Grow _ Old).
  exact (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Read).
Qed.

Theorem major_or_unallocated fuel v shape nested a b c d classes e f g h src n m
    nf nc nr nrT majorT majorR :
  Generation fuel v shape nested a b c d classes e f g h src n m nf nc nr nrT majorT majorR ->
  majorR = majorT \/
  exists k pins after mid,
    run AguaCheckerSourceProgram k "target_rec_pins" [shape;src;n] m = Ok (pins,after) /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) (append_code middleCode Skip)
      (setLoc (State after (localsInit [v;shape;nested;a;b;c;d;classes;e;f;g;h;src;n]))
        14 (hd (W 0) pins)) = Ok (Normal,mid) /\
    top (heap mid) <= U (add classes (W 3)).
Proof.
  intros (l & prepared & ready & majors & num & temp & next & clear & final &
      _ & _ & Stage & _ & _ & Install & Flush & Last).
  destruct Stage as (k & pins & after & mid & endLocals & _ & Pins & _ & Middle &
    _ & First & End).
  destruct (Z_lt_ge_dec (U (add classes (W 3))) (top (heap mid))) as [Old|Later].
  - left. apply (reads (heap mid) final (add classes (W 3)) majorT majorR); [|exact Old|exact First|exact Last].
    exact (chain (heap mid) ready final (finish _ _ _ _ End)
      (later _ _ _ _ _ _ _ _ _ _ _ _ Install Flush)).
  - right. exists k,pins,after,mid. split; [exact Pins|]. split; [exact Middle|lia].
Qed.

End AguaLPendingBlockMajors.
Print Assumptions AguaLPendingBlockMajors.former AguaLPendingBlockMajors.finish
  AguaLPendingBlockMajors.major_or_unallocated.
