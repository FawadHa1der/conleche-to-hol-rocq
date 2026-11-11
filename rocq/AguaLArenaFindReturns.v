(** Successful source find loops return four values; they cannot return an
    empty list, which the word model reserves for an exhausted full table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaFindCode AguaLArenaFindStep.
Import ListNotations X64Words AguaL AguaLArenaFindCode AguaLArenaFindStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFindReturns.
Theorem find_step_return p k sa s values t : step p k (exactFindStep sa) s=Ok (Returned values,t) ->
  values<>[].
Proof.
  intro Run; destruct (exact_step_success p k sa s (Returned values) t Run)
    as [raw [Read [[Base [Signal State]]|[Base [key [Key [[Match [Signal State]]|[Different [Signal State]]]]]]]]];
    try discriminate Signal; injection Signal as Eq; subst values; discriminate.
Qed.
Theorem find_loop_return p fuel sa s values t : exec p fuel (exactFindLoop sa) s=Ok (Returned values,t) -> values<>[].
Proof.
  revert s t; induction fuel as [|fuel IH]; intros s t Run; [discriminate|].
  change (step p (exec p fuel) (exactFindLoop sa) s=Ok (Returned values,t)) in Run.
  unfold exactFindLoop in Run; cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 4)<?U (locals s 2)); cbn [bind] in Run; [|discriminate].
  destruct (step p (exec p fuel) (exactFindStep sa) s) as [[sig mid]|err] eqn:Body; cbn [bind] in Run; [|discriminate].
  destruct sig as [| |rs]; cbn [bind] in Run; [apply IH with (s:=mid) (t:=t); exact Run|discriminate|].
  inversion Run; subst rs mid; apply find_step_return with (p:=p) (k:=exec p fuel) (sa:=sa) (s:=s) (t:=t); exact Body.
Qed.
Print Assumptions find_loop_return.
End AguaLArenaFindReturns.
