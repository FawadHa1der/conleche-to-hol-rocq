(** The checked declaration driver grammar extends the whole active
    EREC prefix through each call. In particular this covers the
    allocating ROM queries used by all three axiom guard paths. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLErecAllocMeaning AguaLEnvRec AguaLEnvRecReadback
  AguaLEnvRecCi AguaLEnvPromoteKeep AguaLErecInitializedPool AguaLPendingDecode
  AguaLPendingDeclSafe AguaLPendingIndBlock AguaLPendingBlockKeep AguaLPendingBlockCheck
  AguaLPendingRomCi AguaLPendingRomCv AguaLInlineBody
  AguaCheckerErecAlloc AguaCheckerErecCi AguaCheckerDlpCopy.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLErecAllocMeaning AguaLEnvPromoteKeep AguaLErecInitializedPool
  AguaLPendingDeclSafe.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleDeclKeep.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram W U exec.
Definition sound k :=
  forall old c s r t, fits c = true -> Keep old (heap s) ->
    exec P k c s = Ok (r,t) -> Keep old (heap t).

Lemma calls old k f args s values t :
  sound k -> supported f (List.length args) = true ->
  Keep old (heap s) -> invoke P (exec P k) f args s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros IH Safe Prior Run. unfold supported in Safe.
  apply orb_true_iff in Safe as [Stable|Other].
  { exact (AguaLPendingBlockKeep.calls old k f args s values t
      (AguaLPendingBlockKeep.all_fuel k) ltac:(unfold AguaLPendingBlockCheck.supported;
        apply orb_true_iff;left;exact Stable) Prior Run). }
  apply orb_true_iff in Other as [Driver|Other].
  { destruct (lookup P f) as [fd|] eqn:Lookup.
    - destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Run)
        as (sig & last & Body & _ & Final).
      rewrite Final.
      exact (IH old (body fd) (State (heap s) (localsInit args)) sig last
        (AguaLPendingDeclSafe.checked _ driver_safe _ _ Driver Lookup) Prior Body).
    - unfold invoke in Run. rewrite Lookup in Run. discriminate. }
  apply orb_true_iff in Other as [Leaf|Fresh].
  - unfold residual in Leaf. apply orb_true_iff in Leaf as [One|Ind].
    + apply andb_true_iff in One as [Which Len].
      destruct args as [|x [|y ys]];try discriminate Len.
      apply orb_true_iff in Which as [Ci|Cv].
      * apply String.eqb_eq in Ci. subst f. exact (AguaLPendingRomCi.ci_kept old k x s values t Prior Run).
      * apply String.eqb_eq in Cv. subst f. exact (AguaLPendingRomCv.rom_cv old k x s values t Prior Run).
    + apply andb_true_iff in Ind as [Name Len]. apply String.eqb_eq in Name. subst f.
      destruct args as [|a [|b [|c [|d [|extra tail]]]]];try discriminate Len.
      exact (AguaLPendingBlockKeep.inductive_kept old k a b c d s values t Prior Run).
  - apply orb_true_iff in Fresh as [Ci|Block].
    + apply andb_true_iff in Ci as [Name Len]. apply String.eqb_eq in Name. subst f.
      destruct args as [|i [|code [|extra tail]]];try discriminate Len.
      destruct (AguaLEnvRecCi.invocation P k "erec_ci" "erec_alloc" "dlp_copy"
        i code s values t (proj1 Prior) checker_erec_ci_lookup checker_erec_alloc_lookup
        checker_dlp_copy_lookup Run) as (ptr & _ & _ & Ext & _).
      exact (AguaLEnvPromoteKeep.grow old k "erec_ci" [i;code] s values t Prior Run Ext).
    + apply andb_true_iff in Block as [Name Len]. apply String.eqb_eq in Name. subst f.
      destruct args as [|i [|extra tail]];try discriminate Len.
      exact (AguaLPendingIndBlock.block_keep old k i s values t Prior Run).
Qed.

Local Opaque invoke.
Lemma step_sound k :
  sound k -> forall old c s r t, fits c = true -> Keep old (heap s) ->
    step P (exec P k) c s = Ok (r,t) -> Keep old (heap t).
Proof.
  intros IH old c.
  induction c as [|x e|a i e|a i e|c IHc d IHd|test c IHc d IHd|test c IHc|
    |es|xs f es|e|g e|a tier i e|dest di source si n|dest di source si n|
    x source i e classes|a tier i e];
    intros s r t Safe Prior Run;cbn [fits] in Safe;try discriminate Safe;cbn [step] in Run.
  - injection Run as Signal Final. subst t. exact Prior.
  - destruct (bind_ok Run) as [v [_ Last]].
    injection Last as Signal Final. subst t. exact Prior.
  - apply Nat.eqb_eq in Safe. subst a.
    destruct (bind_ok Run) as [j [_ Rest]]. destruct (bind_ok Rest) as [v [_ Last]].
    destruct (bound j (words (heap s) (tier0 200)));[|discriminate].
    injection Last as Signal Final. subst t. exact Prior.
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [[sig mid] [One Rest]].
    pose proof (IHc s sig mid C Prior One) as Kept.
    destruct sig.
    + exact (IHd mid r t D Kept Rest).
    + injection Rest as Signal Final. subst t. exact Kept.
    + injection Rest as Signal Final. subst t. exact Kept.
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [yes [_ Branch]]. destruct yes.
    + exact (IHc s r t C Prior Branch).
    + exact (IHd s r t D Prior Branch).
  - destruct (bind_ok Run) as [vs [_ Last]].
    injection Last as Signal Final. subst t. exact Prior.
  - destruct (bind_ok Run) as [args [Args Rest]].
    destruct (bind_ok Rest) as [[vs mid] [Call Last]].
    injection Last as Signal Final. subst t. rewrite setLocs_heap.
    rewrite <- (@AguaLInlineBody.eval_args_length es s args Args) in Safe.
    exact (calls old k f args s vs mid IH Safe Prior Call).
  - destruct (bind_ok Run) as [v [_ Impossible]]. discriminate.
Qed.

Theorem all_fuel k : sound k.
Proof.
  induction k as [|k IH];intros old c s r t Safe Prior Run.
  - rewrite exec_zero in Run. discriminate.
  - rewrite exec_unroll in Run.
    exact (step_sound k IH old c s r t Safe Prior Run).
Qed.

End AguaLPendingRuleDeclKeep.
Print Assumptions ConLeche.AguaLPendingRuleDeclKeep.AguaLPendingRuleDeclKeep.calls
  ConLeche.AguaLPendingRuleDeclKeep.AguaLPendingRuleDeclKeep.step_sound
  ConLeche.AguaLPendingRuleDeclKeep.AguaLPendingRuleDeclKeep.all_fuel.
