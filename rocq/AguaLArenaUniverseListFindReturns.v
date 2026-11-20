(** Successful source find loops return four values; they cannot return an
    empty list, which the word model reserves for an exhausted full table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaStringReadCode AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListFindStep.
Import ListNotations X64Words AguaL AguaLArenaStringReadCode AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListFindStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListFindReturns.
Theorem universe_list_find_step_return p name eqName fuel s values t : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactUniverseListMatch eqName) -> step p (exec p fuel) (universeListFindStep name) s=Ok (Returned values,t) ->
  values<>[].
Proof.
  intros Eq Lookup Run; destruct (universe_list_step_success p name eqName fuel s (Returned values) t Eq Lookup Run)
    as [raw [Read [[Base [Signal State]]|[Base [key [Key [[Match [Record [Signal State]]]|[Different [Signal State]]]]]]]]];
    try discriminate Signal; injection Signal as SameValues; subst values; discriminate.
Qed.
Theorem universe_list_find_loop_return p name eqName fuel s values t : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactUniverseListMatch eqName) -> exec p fuel (universeListFindLoop name) s=Ok (Returned values,t) -> values<>[].
Proof.
  intros Eq Lookup; revert s t; induction fuel as [|fuel IH]; intros s t Run; [discriminate|].
  change (step p (exec p fuel) (universeListFindLoop name) s=Ok (Returned values,t)) in Run.
  unfold universeListFindLoop in Run; cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 4)<?U (locals s 2)); cbn [bind] in Run; [|discriminate].
  destruct (step p (exec p fuel) (universeListFindStep name) s) as [[sig mid]|err] eqn:Body; cbn [bind] in Run; [|discriminate].
  destruct sig as [| |rs]; cbn [bind] in Run; [apply IH with (s:=mid) (t:=t); exact Run|discriminate|].
  inversion Run; subst rs mid; apply universe_list_find_step_return with (p:=p) (name:=name) (eqName:=eqName) (fuel:=fuel) (s:=s) (t:=t); assumption.
Qed.
Print Assumptions universe_list_find_loop_return.
End AguaLArenaUniverseListFindReturns.
