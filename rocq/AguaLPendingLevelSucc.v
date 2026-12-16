(** The succ table throughout an open worker invocation. The scratch
    row list may grow. The complete persistent table stays unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaReadFrameStores
  AguaLArenaHandleTagTable AguaLArenaWordInternCode
  AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode
  AguaLArenaLevelInternInvoke AguaLPendingLevelLeaves AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
  AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaReadFrameStores
  AguaLArenaHandleTagTable AguaLArenaWordInternCode
  AguaLArenaLevelColumnPushInvoke AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode
  AguaLArenaLevelInternInvoke AguaLPendingLevelLeaves AguaLPendingLevelStoreRule.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingLevelSucc.
Local Notation P := AguaCheckerSourceProgram.
Definition rules := Watch "intern_succ" "succ_push" 1 CSucc 55.
Lemma checked : check rules P = true.
Proof. vm_compute; reflexivity. Qed.
Lemma push_code : lookup P "succ_push" =
  Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable).
Proof. reflexivity. Qed.
Lemma find_code : lookup P "succ_find" = Some (exactKeyedFind 7 1).
Proof. reflexivity. Qed.
Lemma intern_code : lookup P "intern_succ" =
  Some (exactWordIntern "succ_find" "succ_push" (W 67108864) (W 2214592512)).
Proof. reflexivity. Qed.
Definition store p m q :=
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x => x) fnvWord m true p q.
Local Opaque AguaCheckerSourceProgram exec invoke.
Lemma leaf p : Leaves rules (Keeps _ (store p)).
Proof.
  intros k args s vs t Len Call old Before. change (List.length args = 1%nat) in Len.
  destruct args as [|a [|extra rest]]; try discriminate Len.
  destruct (level_intern_invoke LevelKind (constructorSchema CSucc) 55 arenaTagTable
    P k "intern_succ" "succ_find" "succ_push" (W 67108864) (W 2214592512)
    s a vs t true p old (levelHasParam arenaTagTable (heap s) a)
    (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    Before eq_refl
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
  intros m u old [F Col] H. exact (read_framed_word_column _ _ _ _ _ _ _ _ _ _ _ _ F Col H).
Qed.
End AguaLPendingLevelSucc.
Print Assumptions AguaLPendingLevelSucc.worker.
