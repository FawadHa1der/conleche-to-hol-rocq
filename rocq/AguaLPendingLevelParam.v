(** The param table throughout an open worker invocation. The scratch
    row list may grow. The complete persistent table stays unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaReadFrameStores
  AguaLArenaWordAppend AguaLArenaWordInternCode
  AguaLArenaWordPushInvoke AguaLArenaWordInternInvoke AguaLPendingLevelLeaves AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaReadFrameStores
  AguaLArenaWordAppend AguaLArenaWordInternCode
  AguaLArenaWordPushInvoke AguaLArenaWordInternInvoke AguaLPendingLevelLeaves AguaLPendingLevelStoreRule.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingLevelParam.
Local Notation P := AguaCheckerSourceProgram.
Definition rules := Watch "intern_param" "param_push" 1 CParam 14.
Lemma checked : check rules P = true.
Proof. vm_compute; reflexivity. Qed.
Lemma push_code : lookup P "param_push" =
  Some (completeWordPush (constructorSchema CParam)).
Proof. reflexivity. Qed.
Lemma find_code : lookup P "param_find" = Some (exactKeyedFind 15 1).
Proof. reflexivity. Qed.
Lemma intern_code : lookup P "intern_param" =
  Some (exactWordIntern "param_find" "param_push" (W 268435456) (W 2415919104)).
Proof. reflexivity. Qed.
Definition store p m q :=
  WordStore word LevelKind (constructorSchema CParam) fnvWord m true p q.
Local Opaque AguaCheckerSourceProgram exec invoke.
Lemma leaf p : Leaves rules (Keeps _ (store p)).
Proof.
  intros k args s vs t Len Call old Before. change (List.length args = 1%nat) in Len.
  destruct args as [|a [|extra rest]]; try discriminate Len.
  destruct (word_intern_invoke word LevelKind (constructorSchema CParam)
    P k "intern_param" "param_find" "param_push" (W 268435456) (W 2415919104)
    s a vs t true p old (W 1)
    (constructor_schema_wf CParam) eq_refl Before
    find_code push_code intern_code Call) as (value & _ & _ & Out).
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
  intros m u old [F Col] H. exact (read_framed_word_store _ _ _ _ _ _ _ _ _ F H).
Qed.
End AguaLPendingLevelParam.
Print Assumptions AguaLPendingLevelParam.worker.
