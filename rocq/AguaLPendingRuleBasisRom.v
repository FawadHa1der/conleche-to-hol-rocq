(** The annotated basis loader builds a vector from the actual
    successful rci_ci calls. Recover the IW bound from the allocation.
    Older slots survive each later iteration, and each older header
    remains available throughout the suffix. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvRecReadback AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLErecStoredFields
  AguaLPendingRuleStartFill AguaLPendingRuleHistories AguaLPendingRuleRecursor
  AguaLPendingRuleCopies AguaLPendingRuleBanks AguaLPendingBasisWidth
  AguaLPendingBlockRecord AguaLPendingRuleSum AguaLPendingRuleStored
  AguaLPendingRuleHeaders AguaLPendingRulePublish
  AguaLPendingPinReadLevel AguaLPendingTempListScratchIwParam
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingRuleBasis AguaLPendingBasisCount AguaLArenaWriteRecord
  AguaCheckerSourcePart042 AguaCheckerSourcePart043 AguaCheckerSourcePart045.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLErecAllocMeaning AguaLErecInitializedPool
  AguaLEnvPromoteCv AguaLEnvPromoteKeep AguaLPendingRuleHistoryWindow
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleBasisRom.
Local Notation P := AguaCheckerSourceProgram.

Lemma walk_code : lookup P "rci_block_to" = Some AguaCheckerSourceFn1376.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub abiFuelM exec invoke run ld64 bound set64 X64Words.eqb.
Local Notation iw := AguaLPendingBlockRecord.cell.
Local Notation pool := AguaLEnvRecReadback.active.
Local Notation block := AguaLPendingRuleBanks.block.
Local Notation as_run := AguaLPendingTempListScratchIwParam.as_run.

Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Local Notation Fits := (AguaLPendingRuleHeaders.Fits input pins).
Local Notation Vector := (AguaLPendingRuleBasis.Vector input pins).
Local Notation Live := AguaLPendingRuleBanks.Live.
Local Notation Published := (AguaLPendingRuleRecursor.Published input pins).
Local Notation take := (AguaLPendingRuleStored.take input pins).

Definition Headers := forall k m src dst n vs t,
  At "rci_block_to" (Datatypes.S k)
    (Call [3%nat;0%nat] "rci_ci" [Var 0]) (State m (localsInit [src;dst;n])) ->
  X64Words.eqb n (W 0) = false -> U dst + U n < wordModulus ->
  run P k "rci_ci" [src] m = Ok (vs,t) -> Fits t (hd (W 0) vs).

Definition Output m t dst n :=
  (forall q, U q < U dst -> iw t q = iw m q) /\ Vector t dst n.

Lemma prepend m after dst n p t :
  X64Words.eqb n (W 0) = false -> U dst + U n < wordModulus ->
  (forall q, iw after q = iw m q) ->
  Fits after p ->
  bound dst (words after (tier0 200)) = true ->
  Keep (pool (set64 after (tier0 200) dst p)) t ->
  Output (set64 after (tier0 200) dst p) t (add dst (W 1)) (sub n (W 1)) ->
  Output m t dst n.
Proof.
  intros More Room Prior Head Slot Keep0 [Same Tail].
  pose proof (AguaLPendingBasisWidth.pred _ More).
  pose proof (U_range (sub n (W 1))).
  assert (Next : U (add dst (W 1)) = U dst + 1) by
    (apply AguaLPendingBlockRecord.offset;lia).
  assert (Prefix : pool (set64 after (tier0 200) dst p) = pool after).
  { unfold AguaLEnvRecReadback.active.
    rewrite read_word_set64_other by discriminate.
    rewrite AguaLArenaWriteRecord.words_set64_other by discriminate. reflexivity. }
  rewrite Prefix in Keep0.
  split.
  - intros q Earlier. rewrite (Same q ltac:(lia)), <- (Prior q).
    unfold iw. apply read_word_set64_index. intro Eq. subst q. lia.
  - intros j Index. destruct (Z.eq_dec j 0) as [->|Pos].
    + rewrite add_zero,(Same dst ltac:(lia)). unfold iw.
      rewrite read_word_here by exact Slot.
      exact (AguaLPendingRuleHeaders.later input pins after t p Keep0 Head).
    + pose proof (Tail (j-1) ltac:(lia)) as Later.
      rewrite add_assoc,add_word_constants in Later. replace (1+(j-1)) with j in Later by lia.
      exact Later.
Qed.

Lemma decide k rest src dst n m r t :
  let s := State m (localsInit [src;dst;n]) in
  let g := Ite (Compare AguaL.Eq (Var 2) (Const (W 0))) (Return [Var 0]) Skip in
  At "rci_block_to" (Datatypes.S k) (Seq g rest) s ->
  step P (exec P k) (Seq g rest) s = Ok (r,t) ->
  (t = s /\ n = W 0) \/
  (X64Words.eqb n (W 0) = false /\
   At "rci_block_to" (Datatypes.S k) rest s /\
   step P (exec P k) rest s = Ok (r,t)).
Proof.
  cbv zeta. intros Site Run.
  cbn [step evalC evalCmp evalArgs evalE bind locals localsInit nth] in Run.
  destruct (X64Words.eqb n (W 0)) eqn:E;cbn [bind step evalArgs evalE] in Run.
  - injection Run as Signal Done. subst t. left. split;[reflexivity|].
    now apply X64Words.eqb_spec in E.
  - right. split;[first [exact E|reflexivity]|]. split;[|exact Run].
    refine (@Second _ _ _ _ _ _ _ _ _ _ Site _).
    cbn [step evalC evalCmp evalE bind locals localsInit nth]. rewrite E. reflexivity.
Qed.

Lemma put k rest s r t :
  At "rci_block_to" (Datatypes.S k) (Seq (St64 200 (Var 1) (Var 3)) rest) s ->
  step P (exec P k) (Seq (St64 200 (Var 1) (Var 3)) rest) s = Ok (r,t) ->
  let mid := State (set64 (heap s) (tier0 200) (locals s 1) (locals s 3)) (locals s) in
  bound (locals s 1) (words (heap s) (tier0 200)) = true /\
  At "rci_block_to" (Datatypes.S k) rest mid /\
  step P (exec P k) rest mid = Ok (r,t).
Proof.
  intros Site Run. cbv zeta. cbn [step evalE bind] in Run.
  destruct (bound (locals s 1) (words (heap s) (tier0 200))) eqn:E;
    cbn [bind] in Run;[|discriminate].
  split;[first [exact E|reflexivity]|]. split;[|exact Run].
  refine (@Second _ _ _ _ _ _ _ _ _ _ Site _).
  cbn [step evalE bind]. rewrite E. reflexivity.
Qed.

Theorem walk fuel src dst n m values t :
  Headers -> U dst + U n < wordModulus ->
  At "rci_block_to" fuel (body AguaCheckerSourceFn1376) (State m (localsInit [src;dst;n])) ->
  run P fuel "rci_block_to" [src;dst;n] m = Ok (values,t) ->
  Output m t dst n.
Proof.
  revert src dst n m values t. induction fuel as [|k IH];intros src dst n m values t
    Build Room Site Run;
    destruct (@invoke_body _ _ _ _ _ _ _ _ walk_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final);[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1376 heap] in Site,Body.
  apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  destruct (decide k _ src dst n m sig last Site Body)
    as [[Done Zero]|(More & Path & Work)].
  - subst last n. split;[intros;reflexivity|]. intros j Range. rewrite zero_unsigned in Range. lia.
  - destruct (take _ _ _ _ _ _ _ _ _ Path Work)
      as (input0 & info & after & AtCi & Read & Ci & StoreSite & Store).
    cbn [evalArgs evalE locals localsInit nth bind] in Read.
    injection Read as Actual. subst input0.
    pose proof (Build k m src dst n info (heap after) AtCi More Room
      (as_run _ _ _ _ _ _ Ci)) as Head.
    pose proof (AguaLPendingRuleSum.quiet k "rci_ci" [src] m info (heap after)
      eq_refl (as_run _ _ _ _ _ _ Ci)) as Before.
    destruct (put _ _ _ _ _ StoreSite Store) as (Slot & TailSite & Tail).
    cbn [setLocs setLoc heap locals Nat.eqb hd tl] in Slot,TailSite,Tail.
    rewrite (@invoke_locals _ _ _ _ _ _ _ Ci) in Slot,TailSite,Tail.
    cbn [locals localsInit nth] in Slot,TailSite,Tail.
    destruct (take _ _ _ _ _ _ _ _ _ TailSite Tail)
      as (args & replies & u & LaterSite & Args & Again & _ & End).
    cbn [evalArgs evalE evalBin bind locals localsInit nth Nat.eqb hd tl] in Args.
    injection Args as Params. subst args.
    cbn [step evalArgs evalE bind setLocs setLoc] in End.
    injection End as Signal Done. subst last.
    cbn [heap setLocs setLoc].
    pose proof (AguaLPendingBasisWidth.pred _ More) as Dec.
    pose proof (U_range (sub n (W 1))).
    assert (Inc : U (add dst (W 1)) = U dst + 1) by
      (apply AguaLPendingBlockRecord.offset;lia).
    set (written := set64 (heap after) (tier0 200) dst (hd (W 0) info)) in *.
    set (next := hd (W 0) (tl info)) in *.
    pose proof (as_run _ _ _ _ _ _ Again) as Rec.
    cbn [heap] in Rec.
    apply (prepend m (heap after) dst n (hd (W 0) info) (heap u));
      [exact More|exact Room|exact Before|exact Head|exact Slot| |].
    + exact (block k "rci_block_to" [next;add dst (W 1);sub n (W 1)] written replies
        (heap u) eq_refl (AguaLPendingRuleHistoryAllocation.reached _ _ _ _ _ _ LaterSite) Rec).
    + exact (IH next (add dst (W 1)) (sub n (W 1)) written replies (heap u) Build ltac:(lia)
        (@Descend _ _ _ _ _ _ _ _ _ _
          [next;add dst (W 1);sub n (W 1)] _ LaterSite eq_refl walk_code) Rec).
Qed.


Lemma allocate k s vs u :
  invoke P (exec P k) "iw_alloc" [locals s 2] s = Ok (vs,u) ->
  U (hd (W 0) vs) + U (locals u 2) < wordModulus.
Proof.
  intro Run.
  destruct (AguaLPendingBlockRecord.alloc _ _ _ _ _ (as_run _ _ _ _ _ _ Run))
    as (Base & Room & _).
  rewrite (@invoke_locals _ _ _ _ _ _ _ Run),Base. exact Room.
Qed.

Lemma allocated k s args vs u :
  evalArgs [Var 2] s = Ok args ->
  invoke P (exec P k) "iw_alloc" args s = Ok (vs,u) ->
  U (hd (W 0) vs) + U (locals u 2) < wordModulus.
Proof.
  intros Read Run. cbn [evalArgs evalE bind] in Read. injection Read as Eq. subst args.
  exact (allocate _ _ _ _ Run).
Qed.

Lemma decode fuel args m values t :
  Headers ->
  At "rci_block" fuel (body AguaCheckerSourceFn1375) (State m (localsInit args)) ->
  run P fuel "rci_block" args m = Ok (values,t) ->
  Vector t (hd (W 0) values) (hd (W 0) (tl values)).
Proof.
  intros Build Site Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBasisCount.block_code
    (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & Values & Final).
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1375 heap] in Body,Site.
  destruct (take _ _ _ _ _ _ _ _ _ Site Body)
    as (addresses & slots & a & _ & _ & _ & Site1 & Body1).
  destruct (take _ _ _ _ _ _ _ _ _ Site1 Body1)
    as (offsets & counts & b & _ & _ & _ & Site2 & Body2).
  destruct (take _ _ _ _ _ _ _ _ _ Site2 Body2)
    as (reset & rs & c & _ & _ & _ & Site3 & Body3).
  destruct (take _ _ _ _ _ _ _ _ _ Site3 Body3)
    as (sizes & bases & u & _ & Read & Alloc & Site4 & Body4).
  pose proof (allocated _ _ _ _ _ Read Alloc) as Room.
  destruct (take _ _ _ _ _ _ _ _ _ Site4 Body4)
    as (actual & replies & done & Path & Args & Call & _ & End).
  cbn [evalArgs evalE evalBin bind setLocs setLoc locals Nat.eqb] in Args.
  injection Args as Params. subst actual.
  cbn [step evalArgs evalE bind setLocs setLoc locals Nat.eqb] in End.
  injection End as Signal Done. subst sig last.
  cbn [retVal] in Values. rewrite (@invoke_locals _ _ _ _ _ _ _ Call) in Values.
  cbn [setLocs setLoc locals Nat.eqb] in Values.
  apply (f_equal heap) in Final. cbn [heap setLocs setLoc] in Final.
  rewrite Values,Final. cbn [hd tl].
  exact (proj2 (walk k (add (locals u 1) (W 8)) (hd (W 0) bases) (locals u 2)
    (heap u) replies (heap done) Build Room
    (@Descend _ _ _ _ _ _ _ _ _ _
      [add (locals u 1) (W 8);hd (W 0) bases;locals u 2] _ Path eq_refl walk_code)
    (as_run _ _ _ _ _ _ Call))).
Qed.

Lemma guard k test why next s r t :
  At "rom_basis_decls_a" (Datatypes.S k) (Seq (Ite test (Stop why) Skip) next) s ->
  step P (exec P k) (Seq (Ite test (Stop why) Skip) next) s = Ok (r,t) ->
  At "rom_basis_decls_a" (Datatypes.S k) next s /\
  step P (exec P k) next s = Ok (r,t).
Proof.
  intros Site Run. cbn [step] in Run.
  destruct (evalC test s) as [[|]|err] eqn:E;cbn [bind step] in Run;[| |discriminate].
  - destruct (evalE why s);discriminate.
  - split;[|exact Run]. refine (@Second _ _ _ _ _ _ _ _ _ _ Site _).
    cbn [step]. rewrite E. reflexivity.
Qed.

Theorem basis : Headers -> AguaLPendingRuleBasis.Decoded input pins.
Proof.
  intros Build fuel s values t Site Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingBasisCount.rom_code Run)
    as (sig & last & Body & Values & Final).
  pose proof (@Descend _ _ _ _ _ _ _ _ _ _ [locals s 1] _ Site eq_refl
    AguaLPendingBasisCount.rom_code) as Path.
  destruct fuel as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn1440] in Body,Path.
  destruct (guard _ _ _ _ _ _ _ Path Body) as [Ready More].
  destruct (take _ _ _ _ _ _ _ _ _ Ready More)
    as (args & vs & u & AtBlock & Args & Call & _ & End).
  cbn [step evalArgs evalE bind setLocs setLoc locals Nat.eqb] in End.
  injection End as Signal Done. subst sig last.
  subst values t. cbn [retVal heap hd tl setLocs setLoc].
  exact (decode k args (heap s) vs (heap u) Build
    (@Descend _ _ _ _ _ _ _ _ _ _ _ _ AtBlock Args AguaLPendingBasisCount.block_code)
    (as_run _ _ _ _ _ _ Call)).
Qed.

Theorem preserve owner k outputs es s args vs t :
  Headers ->
  At owner (Datatypes.S k) (Call outputs "env_push" es) s ->
  evalArgs es s = Ok args ->
  invoke P (exec P k) "env_push" args s = Ok (vs,t) ->
  Live (heap s) -> Published (heap s) -> Live (heap t) /\ Published (heap t).
Proof.
  intro Build.
  exact (AguaLPendingRuleBasis.preserve input pins owner k outputs es s args vs t
    (basis Build)).
Qed.
End Loaded.
End AguaLPendingRuleBasisRom.
Print Assumptions ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.walk_code
  ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.prepend
  ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.decide
  ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.put
  ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.walk
  ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.allocate
  ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.allocated
  ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.decode
  ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.guard
  ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.basis
  ConLeche.AguaLPendingRuleBasisRom.AguaLPendingRuleBasisRom.preserve.
