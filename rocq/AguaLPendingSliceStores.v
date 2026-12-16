(** Extend the existing one-word stores and copy guards to both
    selected tiers. The checked guard on the direct reservation is
    also sufficient when scratch owns the active pool. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLFrontPoolRoom
  AguaLProtectedControlCell AguaLPendingPoolLists AguaLPendingPinAllocate
  AguaLPendingLqPath AguaLPendingSliceCursor AguaLPendingSliceDirect
  AguaLPendingSliceFrontier AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSliceResidue AguaLPendingSliceSingle
  AguaLPendingSliceCopies AguaLPendingSliceBounds AguaLPendingSliceGuards
  AguaLArenaSlots AguaLBceState AguaCheckerSourceProgram
  AguaLStrLs1Pool AguaLPendingPoolPow AguaLPendingPoolSucc
  AguaCheckerSourcePart034 AguaCheckerSourcePart035 AguaCheckerSourcePart041 AguaCheckerSourcePart045 AguaCheckerSourcePart047
  AguaCheckerSourcePart048.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLFrontPoolRoom
  AguaLProtectedControlCell AguaLPendingLqPath AguaLPendingSliceCursor AguaLPendingSliceDirect
  AguaLPendingSliceFrontier AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSliceResidue AguaLPendingSliceSingle
  AguaLPendingSliceCopies AguaLPendingSliceBounds AguaLPendingSliceGuards
  AguaLArenaSlots AguaLBceState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceStores.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram abiFuelM W U add sub set64 exec invoke.
Lemma stored k j a b c tail s :
  clean tail = true ->
  locals s j = poolTop (heap s) ->
  evalE a s = Ok (poolTier (locals s j)) ->
  evalE b s = Ok (poolIndex (locals s j)) ->
  Safe k (Seq (St64T 0 a b c) (Seq (AguaLPendingSliceSingle.publish j) tail)) s.
Proof.
  intros Suffix Top Tier Index. split; [exact I|]. intros t Store.
  split; [|intros u _;exact (silent k tail u Suffix)].
  intros base n x y Eq A B. try unfold AguaLPendingSliceSingle.publish in Eq. injection Eq as Left Right. subst base n.
  cbn [step] in Store. rewrite Tier in Store. cbn [bind] in Store.
  rewrite Index in Store. cbn [bind] in Store.
  destruct (evalE c s) as [data|err]; cbn [bind] in Store; [|discriminate].
  destruct (bound (poolIndex (locals s j))
    (words (heap s) (tierA 0 (poolTier (locals s j))))) eqn:Space; [|discriminate].
  injection Store as Last. subst t.
  cbn [evalE setHeap locals] in A,B. injection A as X. injection B as Y. subst x y.
  intros _. unfold Reserved,PoolRoom. cbn [heap setHeap]. split.
  - unfold poolTop. rewrite read_word_set64_other by discriminate. rewrite Top. reflexivity.
  - rewrite size_set64,one_unsigned. unfold bound in Space. apply Z.ltb_lt in Space.
    change (U (poolIndex (locals s j)) <
      Z.of_nat (List.length (words (heap s) (tierA 0 (poolTier (locals s j)))))) in Space.
    lia.
Qed.
Local Ltac start_proof j :=
  split; [exact I|]; intros a Read;
  rewrite (AguaLPendingSliceDirect.loaded _ j _ _ Read);
  split; [exact I|]; intros b SetTier; cbn [step evalE bind] in SetTier; injection SetTier as B; subst b;
  split; [exact I|]; intros c SetIndex; cbn [step evalE bind] in SetIndex; injection SetIndex as C; subst c;
  split; [apply silent;reflexivity|]; intros d Guard; rewrite (stopped _ _ _ _ _ Guard).
Lemma one owner fd k s :
  single owner = true -> lookup P owner = Some fd -> Safe k (body fd) s.
Proof.
  intros Pick Find. unfold single in Pick.
  apply existsb_exists in Pick as [f [Names Equal]]. apply String.eqb_eq in Equal. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names]; try contradiction.
  - rewrite AguaLPendingPoolPow.code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1110]. start_proof (3%nat). apply stored;reflexivity.
  - rewrite AguaLPendingPoolSucc.pred_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1113]. start_proof (2%nat). apply stored;reflexivity.
  - rewrite AguaLPendingPoolSucc.succ_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1120]. start_proof (2%nat). apply stored;reflexivity.
  - rewrite AguaLPendingPoolLists.rom_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1454]. start_proof (1%nat).
    split; [apply silent;reflexivity|]. intros e SkipAt.
    rewrite (stopped_branch _ _ _ _ _ _ _ _ SkipAt). apply stored; reflexivity.
  - rewrite AguaLPendingPoolLists.str_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1549]. start_proof (1%nat). apply stored;try reflexivity.
    change (Ok (sub (poolTop (heap s)) (evalBin BShl (poolTier (poolTop (heap s))) (W 40))) =
      Ok (poolIndex (poolTop (heap s)))).
    rewrite AguaLStrLs1Pool.source_index. reflexivity.
Qed.
Lemma write j n s :
  locals s j = poolTop (heap s) ->
  PoolRoom (heap s) (locals s j) (locals s n) -> Write (reserve j n) s.
Proof.
  intros Top Space b d x y Cmd First Second. try unfold reserve in Cmd.
  injection Cmd as A B. subst b d. cbn [evalE] in First,Second.
  injection First as X. injection Second as Y. subst x y.
  intros _. split;[rewrite Top;reflexivity|exact Space].
Qed.
Lemma transport k c s t :
  controlSafeb (W 0) helper c = true ->
  unwritten 2 c = true -> unwritten 1 c = true ->
  locals s 2 = poolTop (heap s) ->
  PoolRoom (heap s) (poolTop (heap s)) (locals s 1) ->
  step P (exec P k) c s = Ok (Normal,t) -> Write (reserve 2 1) t.
Proof.
  intros Control Base Count Top Space Run.
  pose proof (@fsound_stepExec P k c s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  pose proof (post_locals Post 2%nat (outside _ _ Base)) as A.
  pose proof (post_locals Post 1%nat (outside _ _ Count)) as B.
  assert (Still : poolTop (heap t) = poolTop (heap s)).
  { rewrite <- exec_unroll in Run.
    exact (exec_control_preserved _ _ _ _ AguaLPendingSliceCopies.closed c s Normal t Control Run). }
  apply write.
  - rewrite A,Top. symmetry. exact Still.
  - unfold PoolRoom. rewrite A,B,Top,(proj2 (post_sizes Post) _). exact Space.
Qed.
Lemma checked k a b c tail s :
  clean c = true -> controlSafeb (W 0) helper c = true ->
  unwritten 2 c = true -> unwritten 1 c = true -> clean tail = true ->
  locals s 2 = poolTop (heap s) ->
  locals s a = poolTier (poolTop (heap s)) ->
  locals s b = poolIndex (poolTop (heap s)) ->
  Safe k (Seq (size_guard a b) (Seq (room_guard a b)
    (Seq c (Seq (reserve 2 1) tail)))) s.
Proof.
  intros Clean Control Base Count End Top Tier Index.
  split; [apply silent;reflexivity|]. intros t First. try unfold size_guard in First.
  destruct (eligible _ _ _ _ First) as [Eq A]. subst t.
  split; [apply silent;reflexivity|]. intros u Second. try unfold room_guard in Second.
  destruct (eligible _ _ _ _ Second) as [Eq B]. subst u.
  cbn [evalC evalE evalCmp bind] in A,B. injection A as Bound. injection B as Room.
  rewrite Tier,Index in Bound,Room.
  pose proof (proj1 (AguaLPendingPinAllocate.size_guards (heap s) (locals s 1) Bound Room)) as Space.
  split; [exact (silent k c s Clean)|]. intros v Copy.
  split; [exact (transport _ c s v Control Base Count Top Space Copy)|].
  intros w _. exact (silent k tail w End).
Qed.
Lemma direct k s : Safe k (body AguaCheckerSourceFn1315) s.
Proof.
  cbn [body AguaCheckerSourceFn1315]. split; [exact I|]. intros t Read.
  split; [apply silent;reflexivity|]. intros u First.
  destruct (eligible _ _ _ _ First) as [Eq A]. subst u.
  split; [apply silent;reflexivity|]. intros v Second.
  destruct (eligible _ _ _ _ Second) as [Eq B]. subst v.
  split;[|intros;exact I]. apply (write 1%nat 0%nat t).
  - rewrite (AguaLPendingSliceDirect.loaded _ 1 _ _ Read). reflexivity.
  - set (x := locals t 1). set (y := locals t 0).
    cbn [evalC evalE evalCmp bind] in A,B. injection A as Bound. injection B as Space.
    pose proof (no_wrap x y Bound) as No.
    change ((U (len64 (heap t) (tierA 0 (poolTier x))) <? U (add (poolIndex x) y)) = false) in Space.
    apply Z.ltb_ge in Space.
    assert (Order : U (poolIndex x) <= U x).
    { rewrite pool_index_unsigned. apply Z.mod_le; [exact (proj1 (U_range _))|lia]. }
    rewrite add_unsigned,Z.mod_small in Space by
      (pose proof (U_range (poolIndex x));pose proof (U_range y);lia).
    pose proof (observed_length_le (tierA 0 (poolTier x)) (heap t)).
    unfold PoolRoom. lia.
Qed.
Local Ltac vector tier index :=
  split; [exact I|]; intros a Read;
  rewrite (AguaLPendingSliceDirect.loaded _ 2 _ _ Read);
  split; [exact I|]; intros b SetTier; cbn [step evalE bind] in SetTier; injection SetTier as B; subst b;
  split; [exact I|]; intros c SetIndex; cbn [step evalE bind] in SetIndex; injection SetIndex as C; subst c;
  apply (checked _ tier index); reflexivity.
Lemma many owner fd k s :
  copies owner = true -> lookup P owner = Some fd -> Safe k (body fd) s.
Proof.
  intros Pick Find. unfold copies in Pick.
  apply existsb_exists in Pick as [f [Names Equal]]. apply String.eqb_eq in Equal. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names]; try contradiction.
  - rewrite rom_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1460].
    split; [apply silent;reflexivity|]. intros t0 _.
    split; [apply silent;reflexivity|]. intros t1 _.
    split; [apply silent;reflexivity|]. intros t2 _.
    split; [apply silent;reflexivity|]. intros t3 _.
    vector (4%nat) (5%nat).
  - rewrite stack_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1538]. vector (4%nat) (5%nat).
  - rewrite AguaLPendingPoolLists.lists_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1531]. vector (5%nat) (6%nat).
  - rewrite direct_code in Find. injection Find as Eq. subst fd. exact (direct k s).
Qed.
End AguaLPendingSliceStores.
