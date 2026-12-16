(** Checked vector copies into the active pool and the direct room
    reservation. All four control writes are preceded by capacity
    guards in the same wrapper. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLFrontPoolRoom
  AguaLProtectedControlCell AguaLPendingPoolLists AguaLPendingPinAllocate
  AguaLPendingLqPath AguaLPendingSliceCursor AguaLPendingSliceDirect
  AguaLPendingSliceFrontier AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSliceResidue AguaLPendingSliceSingle
  AguaLPendingDriver AguaLPendingScratchPool AguaCheckerSourceProgram
  AguaCheckerSourcePart041 AguaCheckerSourcePart045 AguaCheckerSourcePart047
  AguaCheckerSourcePart048.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCapacityWords
  AguaLArenaMemory AguaLArenaPool AguaLArenaPoolAddress AguaLFrontPoolRoom
  AguaLProtectedControlCell AguaLPendingLqPath AguaLPendingSliceCursor AguaLPendingSliceDirect
  AguaLPendingSliceFrontier AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSliceResidue AguaLPendingSliceSingle
  AguaLPendingDriver AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceCopies.
Local Notation P := AguaCheckerSourceProgram.
Definition copies f := existsb (String.eqb f) ["rom_put";"stk_pool";"spn_ls";"pool_room"].
Definition helper f := String.eqb f "spn_pool".
Lemma closed : ControlClosed (W 0) helper P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma rom_code : lookup P "rom_put" = Some AguaCheckerSourceFn1460.
Proof. reflexivity. Qed.
Lemma stack_code : lookup P "stk_pool" = Some AguaCheckerSourceFn1538.
Proof. reflexivity. Qed.
Lemma direct_code : lookup P "pool_room" = Some AguaCheckerSourceFn1315.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U add sub set64 exec invoke.
Lemma eligible k cond s t :
  step P (exec P k) (Ite cond (Stop (Const (W 0))) Skip) s = Ok (Normal,t) ->
  t = s /\ evalC cond s = Ok false.
Proof.
  intro Run. cbn [step] in Run.
  destruct (evalC cond s) as [[|]|err]; cbn [bind step evalE] in Run; try discriminate.
  injection Run as End. subst t. split; reflexivity.
Qed.
Definition reserve j n := St64 1 (Const (W 0)) (Binary BAdd (Var j) (Var n)).
Lemma write j n s :
  locals s j = poolTop (heap s) ->
  PoolRoom (heap s) (locals s j) (locals s n) -> Write (reserve j n) s.
Proof.
  intros Top Space b d x y Cmd First Second. try unfold reserve in Cmd.
  injection Cmd as A B. subst b d. cbn [evalE] in First,Second.
  injection First as X. injection Second as Y. subst x y.
  intros [Cur _] Off. assert (Tag : poolTier (locals s j) = W 0) by (rewrite Top;exact (Cur Off)).
  split;[exact Tag|]. unfold PoolRoom in Space. rewrite Tag,low_tier in Space. exact Space.
Qed.
Definition unwritten j c := negb (existsb (Nat.eqb j) (AguaLBce.writes c)).
Lemma outside j c : unwritten j c = true -> ~ In j (AguaLBce.writes c).
Proof.
  unfold unwritten. intros Un Hit.
  assert (Marked : existsb (Nat.eqb j) (AguaLBce.writes c) = true).
  { apply existsb_exists. exists j. split; [exact Hit|apply Nat.eqb_refl]. }
  rewrite Marked in Un. discriminate.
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
    exact (exec_control_preserved _ _ _ _ closed c s Normal t Control Run). }
  apply write.
  - rewrite A,Top. symmetry. exact Still.
  - unfold PoolRoom. rewrite A,B,Top,(proj2 (post_sizes Post) _). exact Space.
Qed.
Definition size_guard a b :=
  Ite (Compare Ult (Len64T 0 (Var a)) (Var b)) (Stop (Const (W 0))) Skip.
Definition room_guard a b :=
  Ite (Compare Ult (Binary BSub (Len64T 0 (Var a)) (Var b)) (Var 1)) (Stop (Const (W 0))) Skip.
Lemma checked k a b c tail s :
  clean c = true -> controlSafeb (W 0) helper c = true ->
  unwritten 2 c = true -> unwritten 1 c = true -> clean tail = true ->
  locals s 2 = poolTop (heap s) ->
  locals s a = poolTier (poolTop (heap s)) ->
  locals s b = poolIndex (poolTop (heap s)) ->
  Validated k (Seq (size_guard a b) (Seq (room_guard a b)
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
Lemma no_wrap x y : (U (add x y) <? U x) = false -> U x + U y < wordModulus.
Proof.
  intro Bound. apply Z.ltb_ge in Bound. rewrite add_unsigned in Bound.
  pose proof (U_range x). pose proof (U_range y).
  destruct (Z_lt_ge_dec (U x + U y) wordModulus) as [Inside|Outside];[exact Inside|].
  assert (Eq : (U x + U y) mod wordModulus = U x + U y - wordModulus).
  { symmetry. apply Z.mod_unique with (q := 1). left;lia. lia. }
  lia.
Qed.
Lemma direct k s : Validated k (body AguaCheckerSourceFn1315) s.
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
Lemma entry owner fd k s :
  copies owner = true -> lookup P owner = Some fd -> Validated k (body fd) s.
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
Lemma reached input pins owner k c s :
  site abiFuelM (loaded input pins) owner k c s -> copies owner = true -> Validated k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Pick.
  - discriminate Pick.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid Prefix).
  - destruct b; [exact (proj1 (IH Pick))|exact (proj2 (IH Pick))].
  - exact (silent _ _ _ (IH Pick)).
  - exact (IH Pick).
  - exact (entry _ _ _ _ Pick Lookup).
Qed.
Definition Remaining input pins :=
  forall owner k b d s x y,
    writer owner = true -> single owner = false -> copies owner = false ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k) (St64 1 (Const (W 0)) (Binary BAdd b d)) s ->
    evalE b s = Ok x -> evalE d s = Ok y -> Fits s x y.
Theorem room input pins : Remaining input pins -> Room input pins.
Proof.
  intro Rest. apply AguaLPendingSliceSingle.room.
  intros owner k b d s x y Allowed Several Path Base Count.
  destruct (copies owner) eqn:Pick.
  - exact (reached _ _ _ _ _ _ Path Pick b d x y eq_refl Base Count).
  - exact (Rest _ _ _ _ _ _ _ Allowed Several Pick Path Base Count).
Qed.
Theorem ready input pins m n :
  Handoff input pins m n -> Remaining input pins -> Arithmetic input pins -> Ready m.
Proof.
  intros Hand Other Math.
  exact (AguaLPendingSliceResidue.ready _ _ _ _ Hand
    (targets _ _ (room input pins Other)) Math).
Qed.
End AguaLPendingSliceCopies.
Print Assumptions AguaLPendingSliceCopies.closed AguaLPendingSliceCopies.checked
  AguaLPendingSliceCopies.direct AguaLPendingSliceCopies.entry
  AguaLPendingSliceCopies.reached AguaLPendingSliceCopies.room AguaLPendingSliceCopies.ready.
