(** Successful source find loops return four values; they cannot return an
    empty list, which the word model reserves for an exhausted full table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindStep.
Import ListNotations X64Words AguaL AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralKindFindReturns.
Theorem literal_kind_find_step_return kind p name eqName fuel s values t : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactLiteralMatch kind eqName) -> step p (exec p fuel) (literalFindStep name) s=Ok (Returned values,t) ->
  values<>[].
Proof.
  intros Eq Lookup Run; destruct (literal_kind_step_success kind p name eqName fuel s (Returned values) t Eq Lookup Run)
    as [raw [Read [[Base [Signal State]]|[Base [key [Key [[Match [Record [Signal State]]]|[Different [Signal State]]]]]]]]];
    try discriminate Signal; injection Signal as SameValues; subst values; discriminate.
Qed.
Theorem literal_kind_find_loop_return kind p name eqName fuel s values t : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactLiteralMatch kind eqName) -> exec p fuel (literalFindLoop name) s=Ok (Returned values,t) -> values<>[].
Proof.
  intros Eq Lookup; revert s t; induction fuel as [|fuel IH]; intros s t Run; [discriminate|].
  change (step p (exec p fuel) (literalFindLoop name) s=Ok (Returned values,t)) in Run.
  unfold literalFindLoop in Run; cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 4)<?U (locals s 2)); cbn [bind] in Run; [|discriminate].
  destruct (step p (exec p fuel) (literalFindStep name) s) as [[sig mid]|err] eqn:Body; cbn [bind] in Run; [|discriminate].
  destruct sig as [| |rs]; cbn [bind] in Run; [apply IH with (s:=mid) (t:=t); exact Run|discriminate|].
  inversion Run; subst rs mid; apply literal_kind_find_step_return with(kind:=kind) (p:=p) (name:=name) (eqName:=eqName) (fuel:=fuel) (s:=s) (t:=t); assumption.
Qed.
Print Assumptions literal_kind_find_loop_return.
End AguaLArenaLiteralKindFindReturns.
