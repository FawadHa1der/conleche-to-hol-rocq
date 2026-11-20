(** Full execution of the actual universe-list cons-find loop agrees with the
    finite probe model.  OutOfFuel/bounds errors cannot yield this theorem. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaProbe AguaLArenaStringReadCode AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListFindModel.
Import ListNotations X64Words AguaL AguaLArenaProbe AguaLArenaStringReadCode AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListFindModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListFindLoop.
Theorem universe_list_find_loop p name eqName fuel s r t : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactUniverseListMatch eqName) -> exec p fuel (universeListFindLoop name) s=Ok (r,t) ->
  heap t=heap s /\ ((r=Normal /\ universeListProbeAt s=[]) \/
    exists values,r=Returned values /\ universeListProbeAt s=values).
Proof.
  intros Eq Lookup; revert s r t; induction fuel as [|fuel IH]; intros s r t Run; [discriminate|].
  change (step p (exec p fuel) (universeListFindLoop name) s=Ok (r,t)) in Run.
  unfold universeListFindLoop in Run; cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 4)<?U (locals s 2)) eqn:Condition; cbn [bind] in Run.
  - apply Z.ltb_lt in Condition.
    destruct (step p (exec p fuel) (universeListFindStep name) s) as [[sig mid]|err] eqn:Body;
      cbn [bind] in Run; [|discriminate].
    destruct (universe_list_step_model p name eqName fuel s sig mid Eq Lookup Body Condition) as [Memory [Return|Next]].
    + destruct Return as [values [Signal Model]]; subst sig; inversion Run; subst r t.
      split; [exact Memory|right; exists values; auto].
    + destruct Next as [Signal Model]; subst sig.
      change (exec p fuel (universeListFindLoop name) mid=Ok (r,t)) in Run.
      destruct (IH mid r t Run) as [End Result].
      split; [rewrite End; exact Memory|]; destruct Result as [Normal|Return].
      * left; destruct Normal as [Signal Done]; split; [exact Signal|rewrite Model; exact Done].
      * right; destruct Return as [values [Signal Done]]; exists values; split; [exact Signal|rewrite Model; exact Done].
  - apply Z.ltb_ge in Condition; inversion Run; subst r t; split; [reflexivity|left; split; [reflexivity|]].
    unfold universeListProbeAt; apply probe_full; exact Condition.
Qed.
Print Assumptions universe_list_find_loop.
End AguaLArenaUniverseListFindLoop.
