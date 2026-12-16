(** The saved base and count in pls_arm are enough for the publication.
    The completed recursive promotion preserves the base's tier, and
    both array lengths are fixed by the interpreter. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBce AguaLBceFacts
  AguaLBcePostContract AguaLBcePost AguaLArenaPool AguaLFrontPoolRoom
  AguaLPendingPinAllocate AguaLPendingSliceDirect AguaLPendingSliceCopies
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSlicePoolTier
  AguaCheckerSourceProgram AguaCheckerSourcePart040.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceFacts
  AguaLBcePostContract AguaLBcePost AguaLArenaPool AguaLFrontPoolRoom
  AguaLPendingSliceCopies AguaLPendingSliceBounds AguaLPendingSliceGuards.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSlicePromote.
Local Notation P := AguaCheckerSourceProgram.
Lemma code : lookup P "pls_arm" = Some AguaCheckerSourceFn1303.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add sub exec invoke set64.
Definition promote := Call [5%nat] "promote_l_pool" [Var 0;Var 2;Var 3;Var 4].
Lemma room k s t :
  locals s 4 = poolTop (heap s) ->
  PoolRoom (heap s) (poolTop (heap s)) (locals s 3) ->
  step P (exec P k) promote s = Ok (Normal,t) ->
  Write (reserve 4 3) t.
Proof.
  intros Top Space Run b d x y Cmd Left Right Cap.
  unfold reserve in Cmd. injection Cmd as L R. subst b d.
  cbn [evalE] in Left,Right. injection Left as X. injection Right as Y. subst x y.
  pose proof (@fsound_stepExec P k promote s AguaLBce.empty Normal t Run (holds_empty s)) as Post.
  pose proof (post_locals Post 4%nat (outside 4%nat promote eq_refl)) as A.
  pose proof (post_locals Post 3%nat (outside 3%nat promote eq_refl)) as B.
  rewrite A,B,Top. split.
  - symmetry. exact (AguaLPendingSlicePoolTier.promote k [5%nat]
      [Var 0;Var 2;Var 3;Var 4] s t Run (proj1 Cap)).
  - unfold PoolRoom. rewrite (proj2 (post_sizes Post) _). exact Space.
Qed.
Lemma guarded k s :
  locals s 4 = poolTop (heap s) ->
  locals s 7 = poolTier (poolTop (heap s)) ->
  locals s 8 = poolIndex (poolTop (heap s)) ->
  Safe k (Seq (Ite (Compare Ult (Len64T 0 (Var 7)) (Var 8)) (Stop (Const (W 0))) Skip)
    (Seq (Ite (Compare Ult (Binary BSub (Len64T 0 (Var 7)) (Var 8)) (Var 3))
        (Stop (Const (W 0))) Skip)
      (Seq promote (Seq (reserve 4 3)
        (Seq (Call [6%nat] "pi_ls" [Var 4;Var 3]) (Return [Var 6])))))) s.
Proof.
  intros Top Tier Index. apply after_guard. intro First. apply after_guard. intro Second.
  cbn [evalC evalE evalCmp bind] in First,Second. injection First as Bound. injection Second as Space.
  rewrite Tier,Index in Bound,Space.
  pose proof (proj1 (AguaLPendingPinAllocate.size_guards (heap s) (locals s 3) Bound Space)) as Fits.
  split;[exact I|]. intros t Run. split; [exact (room _ _ _ Top Fits Run)|].
  intros u _. apply silent. reflexivity.
Qed.
Theorem arm k fd s :
  lookup P "pls_arm" = Some fd -> Safe k (body fd) s.
Proof.
  intro Lookup. rewrite code in Lookup. injection Lookup as Eq. subst fd.
  cbn [body AguaCheckerSourceFn1303].
  split;[apply silent;reflexivity|]. intros a _.
  split;[exact I|]. intros b _.
  split;[exact I|]. intros c Read. rewrite (AguaLPendingSliceDirect.loaded _ 4 _ _ Read).
  split;[exact I|]. intros d Tier. cbn [step evalE bind] in Tier. injection Tier as D. subst d.
  split;[exact I|]. intros e Index. cbn [step evalE bind] in Index. injection Index as E. subst e.
  apply guarded;reflexivity.
Qed.
End AguaLPendingSlicePromote.
Print Assumptions AguaLPendingSlicePoolTier.check AguaLPendingSlicePoolTier.alloc
  AguaLPendingSlicePoolTier.sound AguaLPendingSlicePoolTier.promote
  AguaLPendingSlicePromote.room AguaLPendingSlicePromote.arm.
