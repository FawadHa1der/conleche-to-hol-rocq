(** Full execution of the actual literal cons-find loop agrees with the
    finite probe model.  OutOfFuel/bounds errors cannot yield this theorem. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaProbe AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindModel.
Import ListNotations X64Words AguaL AguaLArenaProbe AguaLArenaStringReadCode AguaLArenaLiteralReadCode AguaLArenaLiteralFindCode AguaLArenaLiteralKindFindModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralKindFindLoop.
Theorem literal_kind_find_loop kind p name eqName fuel s r t : lookup p eqName=Some exactLimbsEq ->
  lookup p name=Some (exactLiteralMatch kind eqName) -> exec p fuel (literalFindLoop name) s=Ok (r,t) ->
  heap t=heap s /\ ((r=Normal /\ literalKindProbeAt kind s=[]) \/
    exists values,r=Returned values /\ literalKindProbeAt kind s=values).
Proof.
  intros Eq Lookup; revert s r t; induction fuel as [|fuel IH]; intros s r t Run; [discriminate|].
  change (step p (exec p fuel) (literalFindLoop name) s=Ok (r,t)) in Run.
  unfold literalFindLoop in Run; cbn [step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 4)<?U (locals s 2)) eqn:Condition; cbn [bind] in Run.
  - apply Z.ltb_lt in Condition.
    destruct (step p (exec p fuel) (literalFindStep name) s) as [[sig mid]|err] eqn:Body;
      cbn [bind] in Run; [|discriminate].
    destruct (literal_kind_step_model kind p name eqName fuel s sig mid Eq Lookup Body Condition) as [Memory [Return|Next]].
    + destruct Return as [values [Signal Model]]; subst sig; inversion Run; subst r t.
      split; [exact Memory|right; exists values; auto].
    + destruct Next as [Signal Model]; subst sig.
      change (exec p fuel (literalFindLoop name) mid=Ok (r,t)) in Run.
      destruct (IH mid r t Run) as [End Result].
      split; [rewrite End; exact Memory|]; destruct Result as [Normal|Return].
      * left; destruct Normal as [Signal Done]; split; [exact Signal|rewrite Model; exact Done].
      * right; destruct Return as [values [Signal Done]]; exists values; split; [exact Signal|rewrite Model; exact Done].
  - apply Z.ltb_ge in Condition; inversion Run; subst r t; split; [reflexivity|left; split; [reflexivity|]].
    unfold literalKindProbeAt; apply probe_full; exact Condition.
Qed.
Print Assumptions literal_kind_find_loop.
End AguaLArenaLiteralKindFindLoop.
