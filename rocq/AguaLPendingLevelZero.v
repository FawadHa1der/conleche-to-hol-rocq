(** Preserve the exact physical zero table through the worker. Using
    the invocation outcome suffices: both hits leave the heap unchanged,
    a persistent allocation is impossible, and a scratch insertion has
    already been proved to maintain every hash-table obligation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
  AguaLArenaNullaryAppend AguaLArenaNullaryInternCode AguaLArenaNullaryPushCode
  AguaLArenaFindCode AguaLArenaNullaryInternInvoke AguaLArenaReadFrameStores
  AguaLPendingLevelLeaves AguaCheckerSourceProgram AguaCheckerSourcePart053.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchemas
  AguaLArenaNullaryAppend AguaLArenaNullaryInternCode AguaLArenaNullaryPushCode
  AguaLArenaFindCode AguaLArenaNullaryInternInvoke AguaLArenaReadFrameStores
  AguaLPendingLevelLeaves AguaLPendingLevelStoreRule.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingLevelZero.
Local Notation P := AguaCheckerSourceProgram.
Definition rules := Watch "intern_zero" "zero_push" 0 CZero 8.
Lemma checked : check rules P = true.
Proof. vm_compute; reflexivity. Qed.
Fixpoint growth c :=
  match c with
  | Seq (Ite _ grow Skip) (Return _) => grow
  | Seq _ tail => growth tail
  | _ => Skip
  end.
Lemma push_code : lookup P "zero_push" =
  Some (exactNullaryPush 8 9 (W 8) (growth (body AguaCheckerSourceFn1722))).
Proof. reflexivity. Qed.
Lemma find_code : lookup P "zero_find" = Some (exactNullaryFind 9).
Proof. reflexivity. Qed.
Lemma intern_code : lookup P "intern_zero" = Some (exactNullaryIntern "zero_find" "zero_push").
Proof. reflexivity. Qed.
Definition store p m q := NullaryStore unit word LevelKind (constructorSchema CZero) m true p q.
Local Opaque AguaCheckerSourceProgram exec invoke.
Lemma leaf p : Leaves rules (Keeps _ (store p)).
Proof.
  intros k args s vs t Len Call old Before. change (List.length args = 0%nat) in Len.
  destruct args as [|a rest]; [|discriminate].
  destruct (nullary_intern_invoke unit word LevelKind (constructorSchema CZero) tt P k
    "intern_zero" "zero_find" "zero_push" _ s true p old vs t (W 0)
    ltac:(intros [];reflexivity) (constructor_schema_wf CZero) eq_refl Before
    find_code push_code intern_code Call) as (_ & value & _ & Out).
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
  intros m u old [F _] H. exact (read_framed_nullary_store _ _ _ _ _ _ _ _ _ F H).
Qed.
End AguaLPendingLevelZero.
Print Assumptions AguaLPendingLevelZero.worker.
