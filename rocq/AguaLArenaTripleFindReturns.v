(** Successful source find loops return four values; they cannot return an
    empty list, which the word model reserves for an exhausted full table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaTripleFindCode AguaLArenaTripleFindStep AguaLArenaTripleExprLayout.
Import ListNotations X64Words AguaL AguaLArenaTripleFindCode AguaLArenaTripleFindStep AguaLArenaTripleExprLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleFindReturns.
Local Opaque U W tripleMatch.
Theorem triple_find_step_return kind p k s values t : step p k ((tripleFindStep kind)) s=Ok (Returned values,t) ->
  values<>[].
Proof.
  intro Run; destruct (triple_step_success kind p k s (Returned values) t Run)
    as [raw [Read [[Base [Signal State]]|[Base [key [Key [[Match [Record [Signal State]]]|[Different [Signal State]]]]]]]]];
    try discriminate Signal; injection Signal as Eq; subst values; discriminate.
Qed.
Theorem triple_find_loop_return kind p fuel s values t : exec p fuel ((tripleFindLoop kind)) s=Ok (Returned values,t) -> values<>[].
Proof.
  revert s t; induction fuel as [|fuel IH]; intros s t Run; [discriminate|].
  change (step p (exec p fuel) ((tripleFindLoop kind)) s=Ok (Returned values,t)) in Run.
  unfold tripleFindLoop in Run; cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 4)<?U (locals s 2)); cbn [bind] in Run; [|discriminate].
  destruct (step p (exec p fuel) ((tripleFindStep kind)) s) as [[sig mid]|err] eqn:Body; cbn [bind] in Run; [|discriminate].
  destruct sig as [| |rs]; cbn [bind] in Run; [apply IH with (s:=mid) (t:=t); exact Run|discriminate|].
  inversion Run; subst rs mid; apply (triple_find_step_return kind) with (p:=p) (k:=exec p fuel) (s:=s) (t:=t); exact Body.
Qed.
Print Assumptions triple_find_loop_return.
End AguaLArenaTripleFindReturns.
