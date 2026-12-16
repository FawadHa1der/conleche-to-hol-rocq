(** Close the actual generation call graph by induction on source fuel.
    Map, filter, record, and nested vector writers are justified separately.
    Reuse the established recursor-independent calls unchanged. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls AguaLPendingIwDrivers
  AguaLPendingIwRecMap AguaLPendingIwRecFilter AguaLPendingIwRecFields AguaLPendingIwRecNfs.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls.
Module AguaLPendingIwRecDrivers.

Local Opaque AguaCheckerSourceProgram W U add sub mul.

Lemma writes k name args m vs t :
  Ready k -> writer name (List.length args) = true ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) -> Grows m t.
Proof.
  intros Ready0 Good Run. unfold writer in Good.
  apply existsb_exists in Good as ([f n] & Member & Test).
  cbn [fst snd] in Test. apply andb_true_iff in Test as [Name Size].
  apply String.eqb_eq in Name. subst name.
  unfold writers in Member.
  destruct Member as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]];
    injection E as F N; subst f n.
  - destruct args as [|arg0 [|arg1 [|arg2 [|extra rest]]]]; try discriminate Size.
    exact (AguaLPendingIwRecFilter.filter _ _ _ _ _ _ _ Run).
  - exact (AguaLPendingIwRecMap.group _ _ _ _ _ Ready0 Run).
  - destruct args as [|arg0 [|arg1 [|arg2 [|arg3 [|arg4 [|arg5 [|arg6 [|extra rest]]]]]]]]; try discriminate Size.
    exact (AguaLPendingIwRecFields.fields _ _ _ _ _ _ _ _ _ _ _ Ready0 Run).
  - exact (AguaLPendingIwRecMap.groups _ _ _ _ _ Ready0 Run).
  - exact (AguaLPendingIwRecNfs.classes _ _ _ _ _ Ready0 Run).
  - destruct args as [|arg0 [|extra rest]]; try discriminate Size.
    exact (AguaLPendingIwRecFields.erase _ _ _ _ _ Run).
  - exact (AguaLPendingIwRecMap.formers _ _ _ _ _ Ready0 Run).
  - exact (AguaLPendingIwRecMap.specialized _ _ _ _ _ Ready0 Run).
Qed.

Theorem run_grows name k args m vs t :
  allowed name (List.length args) = true ->
  run AguaCheckerSourceProgram k name args m = Ok (vs,t) -> Grows m t.
Proof.
  revert name args m vs t.
  induction k as [k IH] using lt_wf_ind.
  assert (Ready0 : Ready k).
  { intros l Lt. exact (IH l Lt). }
  intros name args m vs t Safe Run. unfold allowed in Safe.
  apply orb_true_iff in Safe as [Driver|Rest].
  - exact (ordinary allowed driver _ _ _ _ _ _ checked Ready0 Driver Run).
  - apply orb_true_iff in Rest as [Write|Base].
    + exact (writes _ _ _ _ _ _ Ready0 Write Run).
    + exact (AguaLPendingIwDrivers.run_grows _ _ _ _ _ _ Base Run).
Qed.

Theorem ready k : Ready k.
Proof. intros l _ name. exact (run_grows name l). Qed.

End AguaLPendingIwRecDrivers.
Print Assumptions AguaLPendingIwRecDrivers.writes
  AguaLPendingIwRecDrivers.ready.
