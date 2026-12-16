(** The pass forwards the sorted shape in field 3. The index checks
    and constructor pushes do not change the forwarded shape. At the
    final pin site the former sample is therefore the original count. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwDrivers AguaLPendingIwSorted AguaLPendingIwShape
   AguaLPendingIwMembers AguaLPendingIwCtorsGo AguaLPendingIwList AguaLPendingBlockLengths
   AguaLPendingIwWrites AguaLPendingIwPass AguaLPendingIwMonotone
   AguaLPendingIwSorts AguaLPendingBlockSites AguaLPendingBlockGen
   AguaLPendingBlockPins AguaLPendingBlockPrepare AguaLPendingBlockMajors
   AguaLPendingIndBranch AguaLFrontIdGet AguaCheckerSourcePart006.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwDrivers AguaLPendingIwSorted AguaLPendingBlockSites
  AguaLPendingBlockGen AguaLPendingIndBranch AguaLFrontIdGet AguaLPendingIwList.
Module AguaLPendingIwFormer.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Definition Forwarded m original t pass :=
  U (add pass (W 3)) < top t /\
  Moved m original t (cell t (add pass (W 3))).

Definition Carried m shape t pass :=
  U (add pass (W 4)) < top t /\
  U (add pass (W 5)) < top t /\
  (U shape + 9 <= top m ->
   forall widths, AguaLPendingIwMembers.Old m (cell m shape) (cell m (add shape (W 1))) widths ->
   Vector t (cell t (add pass (W 4))) (cell t (add pass (W 5))) widths).

Lemma align fuel v shape raw m vs t mid ptr n widths :
  run AguaCheckerSourceProgram fuel "check_block_inds" [v;shape;raw] m = Ok (vs,t) ->
  Grows t mid -> U shape + 9 <= top m ->
  AguaLPendingIwMembers.Old m (cell m shape) (cell m (add shape (W 1))) widths ->
  ld64 mid (tier0 200) (hd (W 0) (tl (tl (tl vs)))) = Ok ptr ->
  ld64 mid (tier0 200) (add (hd (W 0) (tl (tl (tl vs)))) (W 1)) = Ok n ->
  hd (W 0) (tl (tl vs)) = n /\ AguaLPendingIwMembers.Old mid ptr n widths.
Proof.
  intros Run Grow Bound Rows Ptr Len.
  destruct (later _ _ _ _ _ (installed _ _ _ _ _ _ _ Run) Grow)
    as (_ & Count & Base & Across).
  destruct (AguaLPendingBlockLengths.install _ _ _ _ _ _ _ Run)
    as (length0 & Read & Number & _).
  specialize (Count Bound). specialize (Base Bound).
  unfold cell in Count, Base. rewrite (front_id_ld64 _ _ _ _ Len) in Count.
  rewrite (front_id_ld64 _ _ _ _ Ptr) in Base.
  rewrite Count, Base. split.
  - rewrite (front_id_ld64 _ _ _ _ Read). exact (U_injective _ _ Number).
  - exact (AguaLPendingIwMembers.keep _ _ _ _ _ Across Rows).
Qed.

Theorem transport fuel v shape raw m vs t :
  run AguaCheckerSourceProgram fuel "check_block_pass" [v;shape;raw] m = Ok (vs,t) ->
  Forwarded m shape t (hd (W 0) vs) /\ Carried m shape t (hd (W 0) vs).
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ check_block_pass_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct fuel as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn0196 body] in Body. reduce_body Body.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_inds" ?ps ?heap0] =>
      destruct (run prog fk "check_block_inds" ps heap0) as [[r1 m1]|err] eqn:Call1;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "flush_caches" ?ps ?heap0] =>
      destruct (run prog fk "flush_caches" ps heap0) as [[r2 m2]|err] eqn:Call2;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [rows|err] eqn:Ptr; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [n|err] eqn:Len; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_ctors" ?ps ?heap0] =>
      destruct (run prog fk "check_block_ctors" ps heap0) as [[r3 m3]|err] eqn:Call3;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "block_nest_ctx" ?ps ?heap0] =>
      destruct (run prog fk "block_nest_ctx" ps heap0) as [[r4 m4]|err] eqn:Call4;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [owner|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [num|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_classes" ?ps ?heap0] =>
      destruct (run prog fk "check_block_classes" ps heap0) as [[r5 m5]|err] eqn:Call5;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_positivity" ?ps ?heap0] =>
      destruct (run prog fk "check_block_positivity" ps heap0) as [[r6 m6]|err] eqn:Call6;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "class_seeds" ?ps ?heap0] =>
      destruct (run prog fk "class_seeds" ps heap0) as [[r7 m7]|err] eqn:Call7;
        reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "nest_seeds" ?ps ?heap0] =>
      destruct (run prog fk "nest_seeds" ps heap0) as [[r8 m8]|err] eqn:Call8;
        reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [off1|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [len1|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [off2|err]; reduce_body Body; [|discriminate]
  end.
  match type of Body with
  | context [ld64 ?mem ?arr ?idx] =>
      destruct (ld64 mem arr idx) as [len2|err]; reduce_body Body; [|discriminate]
  end.
  rewrite invoke_from_run in Body; cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?prog ?fk "check_block_pass_rec" ?ps ?heap0] =>
      destruct (run prog fk "check_block_pass_rec" ps heap0) as [[r9 m9]|err] eqn:Call9;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc setHeap] in Final. subst t. rewrite Result. cbn [retVal hd tl].
  pose proof (installed _ _ _ _ _ _ _ Call1) as Origin.
  pose proof (checked_call "flush_caches" _ _ _ _ _ Call2 eq_refl) as Before.
  pose proof (chain _ _ _ (checked_call "block_nest_ctx" _ _ _ _ _ Call4 eq_refl)
    (chain _ _ _ (checked_call "check_block_classes" _ _ _ _ _ Call5 eq_refl)
    (chain _ _ _ (checked_call "check_block_positivity" _ _ _ _ _ Call6 eq_refl)
    (chain _ _ _ (checked_call "class_seeds" _ _ _ _ _ Call7 eq_refl)
                 (checked_call "nest_seeds" _ _ _ _ _ Call8 eq_refl))))) as Later.
  pose proof (chain _ _ _ Before (chain _ _ _
    (checked_call "check_block_ctors" _ _ _ _ _ Call3 eq_refl) Later)) as Through.
  destruct (AguaLPendingIwWrites.record_frame _ 19 _ _ _ _ _
    AguaLPendingIwWrites.record19 ltac:(lia) ltac:(unfold wordModulus; lia) Call9)
    as (Grow & Base & End & Safe).
  change (top m9 = top m8 + 19) in End.
  pose proof (AguaLPendingIwPass.forwarded _ _ _ _ _ 3 Call9 ltac:(lia)) as Read.
  change (cell m9 (add (hd (W 0) r9) (W 3)) = hd (W 0) (tl (tl (tl r1)))) in Read.
  split.
  - unfold Forwarded. rewrite Read. split.
    + rewrite offset by lia. lia.
    + exact (later _ _ _ _ _ Origin (chain _ _ _ Through Grow)).
  - pose proof (AguaLPendingIwPass.forwarded _ _ _ _ _ 4 Call9 ltac:(lia)) as Groups.
    pose proof (AguaLPendingIwPass.forwarded _ _ _ _ _ 5 Call9 ltac:(lia)) as Length.
    change (cell m9 (add (hd (W 0) r9) (W 4)) = hd (W 0) r3) in Groups.
    change (cell m9 (add (hd (W 0) r9) (W 5)) = hd (W 0) (tl r3)) in Length.
    unfold Carried. rewrite Groups, Length.
    split; [rewrite offset by lia; lia|]. split; [rewrite offset by lia; lia|].
    intros Bound widths OldRows.
    destruct (align _ _ _ _ _ _ _ _ _ _ _ Call1 Before Bound OldRows Ptr Len)
      as [Same Tail].
    exact (AguaLPendingIwList.keep _ _ _ _ _ (chain _ _ _ Later Grow)
      (AguaLPendingIwCtorsGo.groups _ _ _ _ _ _ _ _ _ _ _ _ Call3 Same Tail)).
Qed.

Theorem forward fuel v shape raw m vs t :
  run AguaCheckerSourceProgram fuel "check_block_pass" [v;shape;raw] m = Ok (vs,t) ->
  Forwarded m shape t (hd (W 0) vs).
Proof.
  intro Run. exact (proj1 (transport _ _ _ _ _ _ _ Run)).
Qed.

Theorem shape fuel v original raw m vs t :
  run AguaCheckerSourceProgram fuel "check_block_pass" [v;original;raw] m = Ok (vs,t) ->
  U (add (hd (W 0) vs) (W 3)) < top t /\
  U (cell t (add (hd (W 0) vs) (W 3))) + 9 <= top t.
Proof.
  intro Run. destruct (forward _ _ _ _ _ _ _ Run) as [A [B _]]. exact (conj A B).
Qed.

Lemma at_pins fuel src n pass shape v nested m nf nc nr nrT majorT majorR :
  U shape + 9 <= top m ->
  RecSite fuel src n pass shape v nested m nf nc nr nrT majorT majorR ->
  cell m (add shape (W 1)) = nf.
Proof.
  intros Bound (k & a & b & c & d & classes & e & f & g & h &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gen).
  destruct Gen as (l & prepared & ready & majors & num & temp & next & clear & final &
    _ & _ & Stage & _).
  destruct Stage as (j & pins & after & mid & endLocals & _ & _ & Sample & _).
  apply (AguaLPendingBlockMajors.former _ _ _ _ _ _ _ _ Sample).
  assert (Small : top m < wordModulus) by (unfold top; exact (proj2 (U_range _))).
  rewrite offset by lia. lia.
Qed.

Lemma tail_count fuel src n pass t ctors nf nc nr nrT majorT majorR original m :
  U original + 9 <= top m ->
  Forwarded m original t pass ->
  TailSite fuel src n pass t ctors nf nc nr nrT majorT majorR ->
  cell m (add original (W 1)) = nf.
Proof.
  intros Old [_ Move]
    (k & v & sortedShape & a & b & c & d & idx & sorted & np & groups & ng &
      pushed & next & flush & clean & p0 & p1 & nested & ready &
      _ & _ & Read & _ & _ & _ & _ & Sorts & _ & _ & _ & Push & _ & Flush & _ & _ & Nest & Rec).
  unfold cell in Move. rewrite (front_id_ld64 _ _ _ _ Read) in Move.
  assert (Grow : Grows t ready).
  { exact (chain _ _ _ (AguaLPendingIwSorts.sorts _ _ _ _ _ _ _ _ _ _ Sorts)
      (chain _ _ _ (quiet_run "cons_block_ctors" _ _ _ _ _ eq_refl Push)
        (chain _ _ _ (quiet_run "flush_caches" _ _ _ _ _ eq_refl Flush)
                     (quiet_run "block_nested_bit" _ _ _ _ _ eq_refl Nest)))). }
  destruct (later _ _ _ _ _ Move Grow) as [Bound [Same _]].
  rewrite <- (Same Old).
  exact (at_pins _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bound Rec).
Qed.

Theorem agree fuel v src n original m forms ctors nf nc nr nrT majorT majorR :
  U original + 9 <= top m ->
  Sites fuel v src n original m forms ctors nf nc nr nrT majorT majorR ->
  forms = nf.
Proof.
  intros Old (k & caps & m1 & names & m2 & members & m3 & first & m4 & second & m5 &
    flush & m6 & raw & m7 & result & m8 &
    _ & Caps & Names & Members & First & Second & Flush & Raw & [Pass Count] & Tail).
  assert (Bound : U original + 9 <= top m7).
  {
    pose proof (AguaLPendingIwMonotone.monotone "block_shape_all_ctors" _ _ _ _ _ eq_refl Caps).
    pose proof (AguaLPendingIwMonotone.monotone "block_caps_ctor_names" _ _ _ _ _ eq_refl Names).
    pose proof (AguaLPendingIwMonotone.monotone "block_shape_member_names" _ _ _ _ _ eq_refl Members).
    pose proof (AguaLPendingIwMonotone.monotone "sl_nodup" _ _ _ _ _ eq_refl First).
    pose proof (AguaLPendingIwMonotone.monotone "sl_nodup" _ _ _ _ _ eq_refl Second).
    pose proof (AguaLPendingIwMonotone.monotone "flush_caches" _ _ _ _ _ eq_refl Flush).
    pose proof (AguaLPendingIwMonotone.monotone "block_raw_rec" _ _ _ _ _ eq_refl Raw).
    lia. }
  rewrite <- (front_id_ld64 _ _ _ _ Count).
  exact (tail_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bound
    (forward _ _ _ _ _ _ _ Pass) Tail).
Qed.

Theorem reached_forms fuel v src n p before original m forms ctors nf nc nr nrT majorT majorR :
  Reached fuel src n p before original m ->
  Sites fuel v src n original m forms ctors nf nc nr nrT majorT majorR ->
  forms = nf.
Proof.
  intros Path Points.
  exact (agree _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (AguaLPendingIwShape.reached _ _ _ _ _ _ _ Path) Points).
Qed.

End AguaLPendingIwFormer.
Print Assumptions AguaLPendingIwFormer.transport AguaLPendingIwFormer.forward AguaLPendingIwFormer.shape
   AguaLPendingIwFormer.at_pins AguaLPendingIwFormer.agree
   AguaLPendingIwFormer.reached_forms.
