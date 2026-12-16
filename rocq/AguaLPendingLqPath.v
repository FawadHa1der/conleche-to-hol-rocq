(** Reach the comparison from the actual worker call. Every sequence
    prefix uses Normal. Branch selection, loop iteration, nested
    arguments and each change of fuel follow the staged interpreter.
    No suffix feasibility is required of a prefix. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLArenaPromotionList
  AguaLArenaMemoFindFunction AguaLPendingValueCalls AguaLPendingLevelMemo
  AguaLPendingLqSlots AguaLPendingLqSites AguaLPendingLqSiteStep
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLArenaPromotionList
  AguaLArenaMemoFindFunction AguaLPendingValueCalls AguaLPendingLevelMemo
  AguaLPendingLqSlots AguaLPendingLqSites AguaLPendingLqSiteStep.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqPath.

Local Opaque AguaCheckerSourceProgram W U run invoke exec add memoFindModel.

Section Root.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation P := AguaCheckerSourceProgram.

Inductive Reach : string -> nat -> stmt -> state -> Prop :=
| Begin fd :
    lookup P root = Some fd ->
    Reach root fuel (body fd) (State initial (localsInit actual))
| First owner k c d s :
    Reach owner (Datatypes.S k) (Seq c d) s ->
    Reach owner (Datatypes.S k) c s
| Second owner k c d s mid :
    Reach owner (Datatypes.S k) (Seq c d) s ->
    step P (exec P k) c s = Ok (Normal,mid) ->
    Reach owner (Datatypes.S k) d mid
| Branch owner k test c d s b :
    Reach owner (Datatypes.S k) (Ite test c d) s ->
    evalC test s = Ok b ->
    Reach owner (Datatypes.S k) (if b then c else d) s
| LoopBody owner k test c s :
    Reach owner (Datatypes.S k) (While test c) s ->
    evalC test s = Ok true ->
    Reach owner (Datatypes.S k) c s
| Iterate owner k test c s mid :
    Reach owner (Datatypes.S k) (While test c) s ->
    evalC test s = Ok true ->
    step P (exec P k) c s = Ok (Normal,mid) ->
    Reach owner k (While test c) mid
| Descend owner k outputs f args s values fd :
    Reach owner (Datatypes.S k) (Call outputs f args) s ->
    evalArgs args s = Ok values ->
    lookup P f = Some fd ->
    Reach f k (body fd) (State (heap s) (localsInit values)).

Definition Inputs names levels z :=
  forall owner k outputs a b s x replies t,
    Reach owner (Datatypes.S k) (Call outputs "lvl_eq_c" [a;b]) s ->
    Site owner a b ->
    evalArgs [a;b] s = Ok [x;z] ->
    run P k "lvl_eq_c" [x;z] (heap s) = Ok (replies,t) ->
    head_word replies = W 2 ->
    (exists slot steps, memoFindModel schema (heap s) x z = [W 0;slot;steps]) ->
    Source names levels (heap s) x z.

Lemma leaf names levels z owner k outputs args s values replies t :
  Inputs names levels z ->
  Valid (heap s) names levels z ->
  Reach owner (Datatypes.S k) (Call outputs "lvl_eq_c" args) s ->
  approved owner args = true ->
  evalArgs args s = Ok values ->
  invoke P (exec P k) "lvl_eq_c" values s = Ok (replies,t) ->
  Valid (heap t) names levels z.
Proof.
  intros Support Good Path Allowed Args Call.
  destruct (approved_site _ _ Allowed) as (a & b & -> & Location).
  assert (Pair : exists x y, values = [x;y]).
  { cbn [evalArgs] in Args.
    destruct (bind_ok Args) as [x [_ Rest]].
    destruct (bind_ok Rest) as [ys [Tail Result]].
    destruct (bind_ok Tail) as [y [_ Last]].
    cbn [bind] in Last. injection Last as Done. subst ys.
    injection Result as Same. exists x,y. exact (eq_sym Same). }
  destruct Pair as (x & y & ->).
  rewrite invoke_from_run in Call.
  destruct (run P k "lvl_eq_c" [x;y] (heap s)) as [[answers after]|err] eqn:Run;
    [|discriminate].
  injection Call as Replies Final. subst t.
  refine (AguaLPendingLqSiteStep.comparison _ _ _ _ _ _ _ _ _ Good _ Run).
  intros Same Yes Miss. subst y.
  exact (Support _ _ _ _ _ _ _ _ _ Path Location Args Run Yes Miss).
Qed.
End Root.
End AguaLPendingLqPath.
Print Assumptions AguaLPendingLqPath.leaf.
