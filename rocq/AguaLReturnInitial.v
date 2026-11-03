(** Exact retOk selection and derivation of the direct-return invariant from
    the same finite argument observations as the stack fallback. The direct
    reserve uses the original Return list's actual temporary requirement. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64 X64Frames AguaL AguaLTemps AguaLCompileExpr AguaLGenStoreValue
  AguaLCompileContext AguaLCompileValues AguaLCommandRegisters AguaLArgsContract AguaLCallArguments
  AguaLReturnFallback AguaLDirectReturnContract.
Import ListNotations X64 X64Frames AguaLTemps AguaLCompileExpr AguaLGenStoreValue
  AguaLCompileContext AguaLCompileValues AguaLCommandRegisters AguaLArgsContract AguaLCallArguments
  AguaLReturnFallback AguaLDirectReturnContract.
Set Implicit Arguments.
Module AguaLReturnInitial.
Definition ReturnAllPre c w l d es budget := ReturnPre c w l d es budget /\
  forall e,In e es -> PoolPre c w l d e (pool c).
Definition directReturnCode c first es n := retRegs c (pool c) 1 es++
  valRax c (without RAX (retFree (pool c) 1 es)) first++zeroRes (List.length (first::es)) (n-List.length (first::es)).
Lemma retOk_nonempty c first es n : retOk (allocation c) (first::es) n=true ->
  (n<=maxRes)%nat /\ (1+List.length es<=n)%nat /\ retSafe (allocation c) first 1 es=true.
Proof.
  unfold retOk; cbn [List.length]; rewrite !andb_true_iff,!Nat.leb_le; intros [[A B] C]; repeat split; auto; lia.
Qed.
Lemma retDirect_nonempty c first es n : retOk (allocation c) (first::es) n=true ->
  retDirect c (first::es) n=Some (directReturnCode c first es n).
Proof. intro Ok; unfold retDirect; rewrite Ok; reflexivity. Qed.
Lemma retDirect_none c es n : retOk (allocation c) es n=false -> retDirect c es n=None.
Proof. intro No; unfold retDirect; rewrite No; reflexivity. Qed.
Theorem direct_initial c w l d first es n budget : ReturnAllPre c w l d (first::es) budget ->
  retOk (allocation c) (first::es) n=true ->
  DirectPre c w l d first es (pool c) 1 (tempsArgs 0 (first::es)).
Proof.
  intros [[Args Layout] Pools] Ok; destruct (@retOk_nonempty c first es n Ok) as [N [Len Selector]].
  constructor.
  - lia.
  - lia.
  - apply AguaLCommandRegisters.pool_distinct.
  - auto.
  - pose proof (args_fit Args); pose proof (args_bound Args); change (8*Z.of_nat (localsCount c+budget)<=X64Words.X64Words.wordModulus)%Z in H; lia.
  - intros j J; apply (args_reserve Args); pose proof (args_bound Args); lia.
  - exact Pools.
  - intros e E; pose proof (args_safe Args e E) as Safe; unfold argsRegion in Safe; rewrite Nat.sub_0_r in Safe; exact Safe.
  - exact (args_layouts Args).
  - apply tempsEs_args.
  - exact Selector.
Qed.
Print Assumptions direct_initial.
End AguaLReturnInitial.
