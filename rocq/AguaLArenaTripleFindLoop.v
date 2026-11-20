(** Full execution of the actual let/projection cons-find loop agrees with the
    finite probe model.  OutOfFuel/bounds errors cannot yield this theorem. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaProbe AguaLArenaTripleFindCode AguaLArenaTripleFindModel AguaLArenaTripleExprLayout.
Import ListNotations X64Words AguaL AguaLArenaProbe AguaLArenaTripleFindCode AguaLArenaTripleFindModel AguaLArenaTripleExprLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTripleFindLoop.
Local Opaque U W tripleMatch.
Theorem triple_find_loop kind p fuel s r t : exec p fuel ((tripleFindLoop kind)) s=Ok (r,t) ->
  heap t=heap s /\ ((r=Normal /\ (tripleProbeAt kind) s=[]) \/
    exists values,r=Returned values /\ (tripleProbeAt kind) s=values).
Proof.
  revert s r t; induction fuel as [|fuel IH]; intros s r t Run; [discriminate|].
  change (step p (exec p fuel) ((tripleFindLoop kind)) s=Ok (r,t)) in Run.
  unfold tripleFindLoop in Run; cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 4)<?U (locals s 2)) eqn:Condition; cbn [bind] in Run.
  - apply Z.ltb_lt in Condition.
    destruct (step p (exec p fuel) ((tripleFindStep kind)) s) as [[sig mid]|err] eqn:Body;
      cbn [bind] in Run; [|discriminate].
    destruct (triple_step_model kind p (exec p fuel) s sig mid Body Condition) as [Memory [Return|Next]].
    + destruct Return as [values [Signal Model]]; subst sig; inversion Run; subst r t.
      split; [exact Memory|right; exists values; auto].
    + destruct Next as [Signal Model]; subst sig.
      change (exec p fuel ((tripleFindLoop kind)) mid=Ok (r,t)) in Run.
      destruct (IH mid r t Run) as [End Result].
      split; [rewrite End; exact Memory|]; destruct Result as [Normal|Return].
      * left; destruct Normal as [Signal Done]; split; [exact Signal|rewrite Model; exact Done].
      * right; destruct Return as [values [Signal Done]]; exists values; split; [exact Signal|rewrite Model; exact Done].
  - apply Z.ltb_ge in Condition; inversion Run; subst r t; split; [reflexivity|left; split; [reflexivity|]].
    unfold tripleProbeAt; apply probe_full; exact Condition.
Qed.
Print Assumptions triple_find_loop.
End AguaLArenaTripleFindLoop.
