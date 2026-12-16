(** The imax table throughout an open worker invocation. The scratch
    row list may grow. The complete persistent table stays unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaReadFrameStores
  AguaLArenaHandleTagTable AguaLArenaPairLevelInternCode
  AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode
  AguaLArenaPairLevelInternInvoke AguaLPendingLevelLeaves AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaReadFrameStores
  AguaLArenaHandleTagTable AguaLArenaPairLevelInternCode
  AguaLArenaPairColumnPushInvoke AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode
  AguaLArenaPairLevelInternInvoke AguaLPendingLevelLeaves AguaLPendingLevelStoreRule.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingLevelIMax.
Local Notation P := AguaCheckerSourceProgram.
Definition rules := Watch "intern_imax" "imax_push" 2 CIMax 57.
Lemma checked : check rules P = true.
Proof. vm_compute; reflexivity. Qed.
Lemma push_code : lookup P "imax_push" =
  Some (completePairColumnPush (constructorSchema CIMax) 57 arenaTagTable).
Proof. reflexivity. Qed.
Lemma find_code : lookup P "imax_find" = Some (exactKeyedFind 13 2).
Proof. reflexivity. Qed.
Lemma intern_code : lookup P "intern_imax" =
  Some (exactPairLevelIntern "imax_find" "imax_push" (W 201326592) (W 2348810240)).
Proof. reflexivity. Qed.
Definition store p m q :=
  PackedColumnStore word LevelKind (constructorSchema CIMax) 57 (W 0) (fun x => x) fnvPair m true p q.
Local Opaque AguaCheckerSourceProgram exec invoke.
Lemma leaf p : Leaves rules (Keeps _ (store p)).
Proof.
  intros k args s vs t Len Call old Before. change (List.length args = 2%nat) in Len.
  destruct args as [|a [|b [|extra rest]]]; try discriminate Len.
  destruct (pair_level_intern_invoke LevelKind (constructorSchema CIMax) 57 arenaTagTable
    P k "intern_imax" "imax_find" "imax_push" (W 201326592) (W 2348810240)
    s a b vs t true p old (pairHasParam arenaTagTable (heap s) a b)
    (constructor_schema_wf CIMax) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    Before eq_refl
    find_code push_code intern_code Call) as (_ & _ & value & _ & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & Off & _)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exists old. exact Before.
  - rewrite Same. exists old. exact Before.
  - discriminate Off.
  - eexists. exact New.
Qed.
Theorem worker p k v g s vs t :
  invoke P (exec P k) "check_value_group" [v;g] s = Ok (vs,t) -> Keeps _ (store p) (heap s) (heap t).
Proof.
  intro Run. refine (AguaLPendingLevelStoreRule.worker _ (store p) rules k v g s vs t checked eq_refl _ (leaf p) Run).
  intros m u old [F Col] H. exact (read_framed_packed_column _ _ _ _ _ _ _ _ _ _ _ _ F Col H).
Qed.
End AguaLPendingLevelIMax.
Print Assumptions AguaLPendingLevelIMax.worker.
