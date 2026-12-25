(** Two forwarding words have the same score. Only the word ending
    in the callback reaches it on a bare constant. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead PickAdmit PickHook PickRun ComposeAdmit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition names := [index 37; core_reduce_bool_name; index 4].
Definition path (last:bool) : graph := [if last then [0;1] else [1;0]; []; []].
Definition actual a b := table names a (path b).
Example read a b : PickRead.accept names a (actual a b)=Some (path b).
Proof.
  apply PickRead.slice. destruct b;unfold names,path.
  all:split;[repeat constructor;cbn;intuition discriminate|].
  all:split;[reflexivity|]. all:split.
  all:try (cbn [valid length];repeat constructor;lia).
  all:repeat split;reflexivity.
Qed.
Example submitted a b f : ComposeAdmit.limit a (path b)<=f ->
  check_declarations f [] (inputs names a (path b))=Accept (actual a b).
Proof.
  intro room. destruct (proj1 (@PickRead.slice names a _ _) (read a b)) as (sep & len & ok & _).
  assert (bound:Forall (below (length names)) (path b)) by (destruct b;repeat constructor;cbn;lia).
  apply (proj2 (@PickAdmit.public names a (path b) f _ len bound)).
  split;[exact sep|]. split;[repeat constructor|auto].
Qed.
Example same_cost b : pay (scores (path b)) [2]=3.
Proof. destruct b;reflexivity. Qed.
Example last_only b :
  PickHook.offset (scores (path b)) (PickHook.marks names (path b)) [2] =
  if b then Some 2 else None.
Proof. destruct b;reflexivity. Qed.
Example blocked a mode ps g n ls f :
  whnf_method (checker_mode mode (S f) (actual a true) ps) g
     (calls names [2] (EConst n ls)) =
  if (2<=?f) && (2<?whnf_round_limit mode)
  then Decline UnsupportedExpression else Decline OutOfFuel.
Proof.
  exact (@PickHook.failure names mode _ ps g a f n ls _ [2] 2 (read a true)
    ltac:(repeat constructor) eq_refl).
Qed.

Print Assumptions read.
Print Assumptions submitted.
Print Assumptions same_cost.
Print Assumptions last_only.
Print Assumptions blocked.
