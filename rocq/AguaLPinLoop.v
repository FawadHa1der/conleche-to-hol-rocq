(** A successful execution of the real pin-data byte loop has compared every
    byte in its remaining range. Fuel exhaustion and bounds failures cannot
    yield this success result. No abstract comparison primitive is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLPinPrefix.
Import ListNotations X64Words AguaL AguaLPinPrefix.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPinLoop.

Definition PinRange a data s := forall j,
  U (locals s 0) <= j < Z.of_nat (List.length data) ->
  getZ (bytes (heap s) a) j = getZ data j.

Lemma pin_condition (data : list byte) s : Z.of_nat (List.length data)<wordModulus ->
  evalC (Compare Ult (Var 0) (Const (W (Z.of_nat (List.length data))))) s =
    Ok (U (locals s 0) <? Z.of_nat (List.length data)).
Proof.
  intro Fit; cbn [evalC evalE bind evalCmp].
  rewrite U_W,Z.mod_small; [reflexivity|lia].
Qed.

Theorem pin_loop_success p fuel a data s r t :
  Z.of_nat (List.length data)<wordModulus ->
  U (locals s 0)<=Z.of_nat (List.length data) ->
  exec p fuel (pinLoop a data) s=Ok (r,t) ->
  r=Normal /\ heap t=heap s /\ PinRange a data s.
Proof.
  revert s r t; induction fuel as [|fuel IH]; intros s r t Fit Index Run; [discriminate|].
  change (step p (exec p fuel) (pinLoop a data) s=Ok (r,t)) in Run.
  unfold pinLoop in Run; cbn [step] in Run.
  rewrite (@pin_condition data s Fit) in Run.
  destruct (U (locals s 0) <? Z.of_nat (List.length data)) eqn:Test; cbn [bind] in Run.
  - apply Z.ltb_lt in Test.
    destruct (step p (exec p fuel) (pinStep a data) s) as [[sig mid]|err] eqn:Body;
      cbn [bind] in Run; [|discriminate].
    destruct (@pin_step_success p (exec p fuel) a data s sig mid Body) as [Signal [State Read]].
    subst sig mid.
    change (exec p fuel (pinLoop a data)
      (setLoc s 0 (add (locals s 0) (W 1)))=Ok (r,t)) in Run.
    assert (Next : U (locals (setLoc s 0 (add (locals s 0) (W 1))) 0)=U (locals s 0)+1).
    { change (U (add (locals s 0) (W 1))=U (locals s 0)+1).
      apply pin_next_unsigned with (limit:=Z.of_nat (List.length data)); assumption. }
    assert (NextBound : U (locals (setLoc s 0 (add (locals s 0) (W 1))) 0)<=Z.of_nat (List.length data))
      by (rewrite Next; lia).
    destruct (IH _ _ _ Fit NextBound Run) as [Normal [Memory Rest]].
    split; [exact Normal|split; [exact Memory|]].
    intros j Range; destruct (Z.eq_dec j (U (locals s 0))) as [Same|Different].
    + subst j; exact Read.
    + apply Rest; rewrite Next; lia.
  - apply Z.ltb_ge in Test; inversion Run; subst r t.
    split; [reflexivity|split; [reflexivity|]].
    intros j Range; lia.
Qed.

Print Assumptions pin_loop_success.
End AguaLPinLoop.
