(** The block checker is sound for arbitrary evaluator fuel and
    arbitrary initial locals. A fixed protected prefix is used through
    nested calls and later loop iterations. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState AguaLInlineBody
  AguaLEnvPromoteKeep AguaLErecInitializedPool AguaLErecAllocMeaning AguaLEnvRec
  AguaLPendingDecode AguaLPendingDeclSafe AguaLPendingRomCi AguaLPendingBlockCheck
  AguaLPendingBlockStores AguaLPendingBlockCopy AguaLPendingBlockRules
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLEnvPromoteKeep AguaLErecInitializedPool AguaLErecAllocMeaning AguaLEnvRec
  AguaLPendingDecode AguaLPendingBlockCheck.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingBlockKeep.

Local Opaque AguaCheckerSourceProgram W U add.
Definition sound k :=
  forall old r c s sig t, fits r c = true ->
    Keep old (heap s) -> valid old r s ->
    exec AguaCheckerSourceProgram k c s = Ok (sig,t) ->
    Keep old (heap t).

Lemma leaves old k name args s values t :
  leaf name (List.length args) = true ->
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Safe Kept Run. unfold leaf in Safe.
  apply orb_true_iff in Safe as [Ci|Rest].
  { apply andb_true_iff in Ci as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|src [|extra tail]]; try discriminate Len.
    exact (AguaLPendingRomCi.ci_kept old k src s values t Kept Run). }
  apply orb_true_iff in Rest as [Caps|Rest].
  { apply andb_true_iff in Caps as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|src [|n [|extra tail]]]; try discriminate Len.
    exact (AguaLPendingBlockCopy.caps old k src n s values t Kept Run). }
  apply orb_true_iff in Rest as [Iw|Rest].
  { apply andb_true_iff in Iw as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|src [|n [|extra tail]]]; try discriminate Len.
    exact (AguaLPendingBlockCopy.iw old k src n s values t Kept Run). }
  apply orb_true_iff in Rest as [Zero|Rest].
  { apply andb_true_iff in Zero as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|src [|extra tail]]; try discriminate Len.
    exact (AguaLPendingBlockCopy.zero old k src s values t Kept Run). }
  apply orb_true_iff in Rest as [Rules|Alloc].
  - apply andb_true_iff in Rules as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|src [|n [|extra tail]]]; try discriminate Len.
    exact (AguaLPendingBlockRules.rules old k src n s values t Kept Run).
  - apply andb_true_iff in Alloc as [Name Len]. apply String.eqb_eq in Name. subst name.
    destruct args as [|n [|extra tail]]; try discriminate Len.
    exact (proj1 (AguaLEnvPromoteKeep.alloc old k n s values t Kept Run)).
Qed.

Lemma put_kept old k r name es args s values t :
  put r name es = true -> Keep old (heap s) -> valid old r s ->
  evalArgs es s = Ok args ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Safe Kept Valid Args Run. destruct es as [|e rest]; [discriminate Safe|].
  cbn [put] in Safe. apply andb_true_iff in Safe as [Name Size].
  apply andb_true_iff in Size as [Len Cover]. apply String.eqb_eq in Name. subst name.
  cbn [evalArgs] in Args. destruct (bind_ok Args) as [d [Index More]].
  destruct (bind_ok More) as [vs [Payload Final]]. injection Final as Same. subst args.
  rewrite <- (@AguaLInlineBody.eval_args_length rest s vs Payload) in Len.
  destruct vs as [|a [|b [|c [|f [|g [|extra tail]]]]]]; try discriminate Len.
  pose proof (AguaLPendingBlockCheck.address old r e 5 s d Valid ltac:(lia) Cover Index) as Space.
  exact (AguaLPendingBlockStores.put old k d a b c f g s values t Kept Space Run).
Qed.

Lemma calls old k name args s values t :
  sound k -> supported name (List.length args) = true -> Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    name args s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros IH Safe Kept Run. unfold supported in Safe.
  apply orb_true_iff in Safe as [Stable|Other].
  - eapply AguaLEnvPromoteKeep.grow; [exact Kept|exact Run|].
    change (ArrExt (erecP (heap s)) (erecP (heap t))).
    rewrite (AguaLPendingDeclSafe.stable_pool _ _ _ _ _ _ Stable Run).
    intros i w At. exact At.
  - apply orb_true_iff in Other as [Driver|Leaf].
    + destruct (lookup AguaCheckerSourceProgram name) as [fd|] eqn:Lookup.
      * destruct (@invoke_body _ _ _ _ _ _ _ _ Lookup Run)
          as (sig & last & Body & _ & Final).
        rewrite Final.
        exact (IH old None (body fd) (State (heap s) (localsInit args)) sig last
          (AguaLPendingBlockCheck.checked _ driver_safe _ _ Driver Lookup) Kept I Body).
      * unfold invoke in Run. rewrite Lookup in Run. discriminate.
    + exact (leaves _ _ _ _ _ _ _ Leaf Kept Run).
Qed.

Lemma step_sound k :
  sound k ->
  forall old r c s sig t, fits r c = true ->
    Keep old (heap s) -> valid old r s ->
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) c s = Ok (sig,t) ->
    Keep old (heap t).
Proof.
  intros IH old r c. revert r.
  induction c as [|x e|a i e|a i e|c IHc d IHd|b c IHc d IHd|b c IHc|
    |es|xs f args|e|gg e|a tier i e|dest di source si n|dest di source si n|
    x source i e classes|a tier i e];
    intros r s sig t Safe Kept Valid Run;
    cbn [fits] in Safe; try discriminate Safe; cbn [step] in Run.
  - injection Run as Signal Final. subst t. exact Kept.
  - destruct (bind_ok Run) as [v [_ Result]].
    injection Result as Signal Final. subst t. exact Kept.
  - destruct (bind_ok Run) as [j [Index Rest]]. destruct (bind_ok Rest) as [v [_ Result]].
    destruct (bound j (words (heap s) (tier0 a))); [|discriminate].
    injection Result as Signal Final. subst t. apply orb_true_iff in Safe as [Iw|Erec].
    + apply Nat.eqb_eq in Iw. subst a. exact Kept.
    + apply andb_true_iff in Erec as [Tier Cover]. apply Nat.eqb_eq in Tier. subst a.
      pose proof (AguaLPendingBlockCheck.address old r i 1 s j Valid ltac:(lia) Cover Index) as Space.
      exact (AguaLEnvPromoteKeep.write old _ j v Kept (proj1 Space)).
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [[signal mid] [First Rest]].
    pose proof (IHc r s signal mid C Kept Valid First) as K.
    destruct signal.
    + exact (IHd (after r c) mid sig t D K
        (AguaLPendingBlockCheck.next old k r c s Normal mid Kept Valid First) Rest).
    + injection Rest as Signal Final. subst t. exact K.
    + injection Rest as Signal Final. subst t. exact K.
  - apply andb_true_iff in Safe as [C D].
    destruct (bind_ok Run) as [yes [_ Branch]]. destruct yes.
    + exact (IHc r s sig t C Kept Valid Branch).
    + exact (IHd r s sig t D Kept Valid Branch).
  - destruct (bind_ok Run) as [yes [_ Branch]]. destruct yes.
    + destruct (bind_ok Branch) as [[signal mid] [Body Rest]].
      pose proof (IHc None s signal mid Safe Kept I Body) as K.
      destruct signal.
      * exact (IH old None (While b c) mid sig t Safe K I Rest).
      * injection Rest as Signal Final. subst t. exact K.
      * injection Rest as Signal Final. subst t. exact K.
    + injection Branch as Signal Final. subst t. exact Kept.
  - injection Run as Signal Final. subst t. exact Kept.
  - destruct (bind_ok Run) as [vs [_ Result]].
    injection Result as Signal Final. subst t. exact Kept.
  - destruct (bind_ok Run) as [vs [Args Rest]]. destruct (bind_ok Rest) as [[rs mid] [Call Result]].
    injection Result as Signal Final. subst t. rewrite setLocs_heap.
    apply orb_true_iff in Safe as [General|Put].
    + rewrite <- (@AguaLInlineBody.eval_args_length args s vs Args) in General.
      exact (calls old k f vs s rs mid IH General Kept Call).
    + exact (put_kept old k r f args vs s rs mid Put Kept Valid Args Call).
  - destruct (bind_ok Run) as [v [_ Impossible]]. discriminate.
Qed.

Theorem all_fuel k : sound k.
Proof.
  induction k as [|k IH]; intros old r c s sig t Safe Kept Valid Run.
  - discriminate.
  - rewrite exec_unroll in Run.
    exact (step_sound k IH old r c s sig t Safe Kept Valid Run).
Qed.

Theorem inductive_kept old k a b c d s values t :
  Keep old (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "check_ind_decl" [a;b;c;d] s = Ok (values,t) ->
  Keep old (heap t).
Proof.
  intros Kept Run.
  exact (calls old k "check_ind_decl" [a;b;c;d] s values t (all_fuel k) eq_refl Kept Run).
Qed.

Theorem extension k a b c d s values t :
  PoolSmall (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "check_ind_decl" [a;b;c;d] s = Ok (values,t) ->
  ArrExt (erecP (heap s)) (erecP (heap t)).
Proof.
  intros Small Call.
  assert (Start : Keep (erecP (heap s)) (heap s)).
  { split; [exact Small|]. intros j w At. exact At. }
  exact (proj2 (inductive_kept _ _ _ _ _ _ _ _ _ Start Call)).
Qed.
End AguaLPendingBlockKeep.
Print Assumptions AguaLPendingBlockKeep.all_fuel.
Print Assumptions AguaLPendingBlockKeep.extension.
