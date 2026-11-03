(** The real selective-zeroing code establishes the exact partial source
    initialization condition justified by the full definite-assignment proof. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare AguaL AguaLCompileContext AguaLLocalState AguaLAllocationFacts
  AguaLDefAssign AguaLDefAssignEntry AguaLFunctionEntry AguaLZeroEntry.
Import ListNotations X64Words X64 X64Hoare AguaLCompileContext AguaLLocalState AguaLAllocationFacts
  AguaLDefAssign AguaLDefAssignEntry AguaLFunctionEntry AguaLZeroEntry.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLPartialInitialization.
Lemma zero_source_heap xs s : AguaL.heap (AguaL.setLocs s xs [])=AguaL.heap s.
Proof. revert s; induction xs; intro s; [reflexivity|cbn [AguaL.setLocs]; rewrite IHxs; reflexivity]. Qed.
Lemma zero_source_local xs s x : AguaL.locals (AguaL.setLocs s xs []) x=
  if contains x xs then W 0%Z else AguaL.locals s x.
Proof.
  revert s; induction xs as [|y xs IH]; intro s; [reflexivity|].
  cbn [AguaL.setLocs]; rewrite IH; cbn [contains existsb AguaL.setLoc AguaL.locals].
  unfold contains; destruct (existsb (Nat.eqb x) xs), (Nat.eqb x y); reflexivity.
Qed.
Definition sourceEntry fd s := AguaL.setLocs s
  (zeroTargets (needZero (AguaL.nparams fd) (AguaL.body fd)) (AguaL.nparams fd) (AguaL.nlocals fd-AguaL.nparams fd)) [].
Lemma sourceEntry_initialized fd vs m s : AguaL.nparams fd<=AguaL.nlocals fd ->
  AguaL.heap s=m -> (forall x, x<AguaL.nparams fd -> AguaL.locals s x=AguaL.localsInit vs x) ->
  Initialized (AguaL.nparams fd) (AguaL.nlocals fd) (AguaL.body fd) vs m (sourceEntry fd s).
Proof.
  intros PN M Params; split; [unfold sourceEntry; rewrite zero_source_heap; exact M|split].
  - intros x X; unfold sourceEntry; rewrite zero_source_local.
    destruct (contains x (zeroTargets (needZero (AguaL.nparams fd) (AguaL.body fd))
      (AguaL.nparams fd) (AguaL.nlocals fd-AguaL.nparams fd))) eqn:E; [|apply Params; exact X].
    apply contains_spec in E; apply targets_spec in E; lia.
  - intros x Need Lo Hi; unfold sourceEntry; rewrite zero_source_local.
    assert (InTarget: contains x (zeroTargets (needZero (AguaL.nparams fd) (AguaL.body fd))
      (AguaL.nparams fd) (AguaL.nlocals fd-AguaL.nparams fd))=true).
    { apply contains_spec,targets_spec; split; [exact Need|lia]. }
    rewrite InTarget; reflexivity.
Qed.
Theorem localEntry_correct c fd l d vs m : localsCount c=AguaL.nlocals fd ->
  AguaL.nparams fd<=AguaL.nlocals fd -> AllocationGood c -> LocalsAt c l d ->
  (8*Z.of_nat (localsCount c)<=wordModulus)%Z -> AguaL.heap l=m ->
  (forall x, x<AguaL.nparams fd -> AguaL.locals l x=AguaL.localsInit vs x) ->
  Triple (localEntry c fd) (fun t=>t=d)
    (fun t=>ZeroListResult c l d (zeroTargets (needZero (AguaL.nparams fd) (AguaL.body fd))
      (AguaL.nparams fd) (AguaL.nlocals fd-AguaL.nparams fd)) t /\
      Initialized (AguaL.nparams fd) (AguaL.nlocals fd) (AguaL.body fd) vs m (sourceEntry fd l)).
Proof.
  intros NL PN Good Locals Fit M Params; unfold localEntry; eapply triple_weaken;
    [intros t E; exact E| |apply zeroLocals_correct; [exact Good|exact Locals|lia|exact Fit]].
  intros t Q; split; [exact Q|apply sourceEntry_initialized; assumption].
Qed.
Print Assumptions localEntry_correct.
End AguaLPartialInitialization.
