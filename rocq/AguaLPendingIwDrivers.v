(** Close the recursive allocation argument by strong induction on
    interpreter fuel. Every writer is applied to its checked number
    of arguments. The check also covers indirect recursive calls. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwPlan AguaLPendingIwStrip AguaLPendingIwSorts
   AguaLPendingIwCalls AguaLPendingIwNames AguaLPendingIwCanonical
   AguaLPendingIwNested AguaLPendingIwContainer AguaLPendingIwFixed.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwPlan.
Module AguaLPendingIwDrivers.

Local Opaque AguaCheckerSourceProgram W U add sub mul.

Lemma writes k name args m vs t :
  Below k -> writer name (List.length args) = true ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) -> Grows m t.
Proof.
  intros Ready Good Run. unfold writer in Good.
  apply existsb_exists in Good as ([f n] & Member & Test).
  cbn [fst snd] in Test. apply andb_true_iff in Test as [Name Size].
  apply String.eqb_eq in Name. subst name.
  unfold writers in Member.
  destruct Member as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]]]];
    injection E as F N; subst f n.
  - destruct args as [|arg0 [|extra rest]]; try discriminate Size.
    exact (proj1 (allocated _ _ _ _ _ Run)).
  - exact (AguaLPendingIwStrip.strip _ _ _ _ _ Run).
  - destruct args as [|arg0 [|arg1 [|arg2 [|arg3 [|arg4 [|arg5 [|arg6 [|arg7 [|arg8 [|arg9 [|extra rest]]]]]]]]]]]; try discriminate Size.
    exact (AguaLPendingIwSorts.vector _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run).
  - destruct args as [|arg0 [|arg1 [|extra rest]]]; try discriminate Size.
    exact (AguaLPendingIwNames.caps _ _ _ _ _ _ Run).
  - destruct args as [|arg0 [|extra rest]]; try discriminate Size.
    exact (AguaLPendingIwNames.members _ _ _ _ _ Run).
  - destruct args as [|arg0 [|extra rest]]; try discriminate Size.
    exact (AguaLPendingIwNames.indices _ _ _ _ _ Run).
  - destruct args as [|arg0 [|arg1 [|arg2 [|extra rest]]]]; try discriminate Size.
    exact (AguaLPendingIwFixed.context_record _ _ _ _ _ _ _ Ready Run).
  - destruct args as [|extra rest]; try discriminate Size.
    exact (AguaLPendingIwFixed.initial _ _ _ _ Run).
  - destruct args as [|arg0 [|extra rest]]; try discriminate Size.
    exact (AguaLPendingIwFixed.singleton _ _ _ _ _ Run).
  - destruct args as [|arg0 [|arg1 [|extra rest]]]; try discriminate Size.
    exact (AguaLPendingIwNames.spine _ _ _ _ _ _ Run).
  - destruct args as [|arg0 [|arg1 [|arg2 [|extra rest]]]]; try discriminate Size.
    exact (AguaLPendingIwCanonical.keys _ _ _ _ _ _ _ Ready Run).
  - destruct args as [|arg0 [|extra rest]]; try discriminate Size.
    exact (AguaLPendingIwNested.phs _ _ _ _ _ Ready Run).
  - destruct args as [|arg0 [|extra rest]]; try discriminate Size.
    exact (AguaLPendingIwNested.roots _ _ _ _ _ Ready Run).
  - destruct args as [|arg0 [|arg1 [|arg2 [|extra rest]]]]; try discriminate Size.
    exact (AguaLPendingIwCanonical.holes _ _ _ _ _ _ _ Ready Run).
  - destruct args as [|arg0 [|arg1 [|arg2 [|arg3 [|arg4 [|arg5 [|arg6 [|arg7 [|extra rest]]]]]]]]]; try discriminate Size.
    exact (AguaLPendingIwNested.seeds _ _ _ _ _ _ _ _ _ _ _ _ Ready Run).
  - destruct args as [|arg0 [|arg1 [|arg2 [|arg3 [|extra rest]]]]]; try discriminate Size.
    exact (AguaLPendingIwContainer.collect _ _ _ _ _ _ _ _ Ready Run).

Qed.

Theorem run_grows name k args m vs t :
  allowed name (List.length args) = true ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) -> Grows m t.
Proof.
  revert name args m vs t.
  induction k as [k IH] using lt_wf_ind.
  assert (Ready : Below k).
  { intros l Lt. exact (IH l Lt). }
  intros name args m vs t Safe Run. unfold allowed in Safe.
  apply orb_true_iff in Safe as [Driver|Rest].
  - exact (ordinary _ _ _ _ _ _ Ready Driver Run).
  - apply orb_true_iff in Rest as [Write|Base].
    + exact (writes _ _ _ _ _ _ Ready Write Run).
    + exact (AguaLPendingIwCalls.run_grows _ _ _ _ _ _ Base Run).
Qed.

Lemma checked_call name k args m vs t :
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) ->
  allowed name (List.length args) = true -> Grows m t.
Proof. intros Run Good. exact (run_grows _ _ _ _ _ _ Good Run). Qed.

End AguaLPendingIwDrivers.
Print Assumptions AguaLPendingIwDrivers.writes AguaLPendingIwDrivers.run_grows.
