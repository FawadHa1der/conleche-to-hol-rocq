(** Expose the exact record fields written by each relevant pinned
    procedure, leaving its complete post-counter growth branch intact. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaHandle AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaPackKey
  AguaLArenaTripleExprLayout AguaLArenaTripleAppend
  AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaPoolPrefix AguaLPendingGraphState AguaLPendingPinRecord AguaLPendingPinPushes AguaLPendingPinFootprint
  AguaLArenaHandle AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaPackKey
  AguaLArenaTripleExprLayout AguaLArenaTripleAppend.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPinWrites.
Local Notation P := AguaCheckerSourceProgram.

Definition written c tail :=
  let x := nth 0 tail (W 0) in let y := nth 1 tail (W 0) in let z := nth 2 tail (W 0) in
  match c with
  | CLit => [W 0;x;y;z]
  | CBVar | CSort => [x]
  | CApp | CConst | CLam | CForall => [packKey x y]
  | CLet => tripleValues TLet x y z
  | CProj => tripleValues TProj x y z
  | CFVar => [x;y]
  | CLevels => [x;y;z]
  | _ => []
  end.
Fixpoint skipHeads n st := match n with
  | O => st
  | Datatypes.S n => match st with Seq _ rest => skipHeads n rest | _ => st end
  end.
Definition post c := skipHeads (match c with
  | CLit | CLevels => 12%nat
  | CSort | CConst | CLet | CProj => 10%nat
  | CFVar => 11%nat
  | _ => 9%nat
  end) (body (code c)).

Definition Covered c := constructorKind c = ExprKind \/ c = CLevels.
Lemma length c tail : Covered c ->
  Z.of_nat (List.length (written c tail)) = U (recordWidth (constructorSchema c)).
Proof. destruct c; intros [Kind|Same]; try discriminate; reflexivity. Qed.
Lemma safe c : Covered c -> suffix c (post c) = true.
Proof. destruct c; intros [Kind|Same]; try discriminate; vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram invoke.
Definition Start c k tail m r t :=
  step P (exec P k) (body (code c)) (State m (localsInit (W 0 :: tail))) = Ok (r,t).
Definition Writes c :=
  forall k tail m r t, Start c k tail m r t -> Added c m (heap t) (written c tail).

Lemma actual c fuel tail s replies t :
  Writes c ->
  invoke P (exec P fuel) (procedure c) (W 0 :: tail) s = Ok (replies,t) ->
  Added c (heap s) (heap t) (written c tail).
Proof.
  intros Prefix Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ (source c) Run)
    as (flag & last & Body & _ & Final). subst t.
  destruct fuel as [|k]; [discriminate Body|]. rewrite exec_unroll in Body.
  exact (Prefix k tail _ _ _ Body).
Qed.

End AguaLPendingPinWrites.
Print Assumptions AguaLPendingPinWrites.length
  AguaLPendingPinWrites.safe
  AguaLPendingPinWrites.actual.
