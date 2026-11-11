(** Exact persistent cons-table presizing from Arena/ConsPresize.lean.
    The guard uses the real wrapping word operations and checked source load. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLConsPresize.

Definition presizeCondition a :=
  CAnd (Compare Eq (Binary BAnd (Var 0) (Const (W 7))) (Const (W 0)))
  (CAnd (Compare Ule (Const (W 8)) (Var 0))
  (CAnd (Compare Ule (Var 0) (Const (W 1152921504606846976)))
  (CAnd (Compare Ule (Binary BAdd (Binary BMul (Var 0) (Const (W 2))) (Const (W 2)))
    (Len64T a (Const (W 0))))
    (Compare Eq (Ld64T a (Const (W 0)) (Const (W 0))) (Const (W 0)))))).
Definition presizeBody a := Seq (Ite (presizeCondition a)
  (St64T a (Const (W 0)) (Const (W 0)) (Binary BSub (Var 0) (Const (W 8)))) Skip)
  (Return [Const (W 0)]).
Definition presizeFunction a := FunDecl 1 1 (presizeBody a).
Definition presizeGate m a n :=
  evalCmp Eq (evalBin BAnd n (W 7)) (W 0) &&
  (evalCmp Ule (W 8) n &&
  (evalCmp Ule n (W 1152921504606846976) &&
   evalCmp Ule (evalBin BAdd (evalBin BMul n (W 2)) (W 2)) (len64 m (tier0 a)))).
Definition presizeOK m a n := presizeGate m a n &&
  evalCmp Eq (getD (W 0) (words m (tier0 a)) 0) (W 0).
Definition presizeMem m a n := if presizeOK m a n
  then set64 m (tier0 a) (W 0) (evalBin BSub n (W 8)) else m.

Lemma presize_tier_zero a : tierA a (W 0)=tier0 a.
Proof. reflexivity. Qed.
Lemma presize_zero_unsigned : U (W 0)=0.
Proof. reflexivity. Qed.
Local Opaque W U evalBin evalCmp len64.

Lemma presize_condition_form a s : evalC (presizeCondition a) s =
  if presizeGate (heap s) a (locals s 0%nat)
  then mapResult (fun v=>evalCmp Eq v (W 0)) (ld64 (heap s) (tier0 a) (W 0))
  else Ok false.
Proof.
  unfold presizeCondition,presizeGate; cbn [evalC evalE bind]; rewrite presize_tier_zero.
  destruct (evalCmp Eq (evalBin BAnd (locals s 0%nat) (W 7)) (W 0)); [|reflexivity].
  destruct (evalCmp Ule (W 8) (locals s 0%nat)); [|reflexivity].
  destruct (evalCmp Ule (locals s 0%nat) (W 1152921504606846976)); [|reflexivity].
  destruct (evalCmp Ule (evalBin BAdd (evalBin BMul (locals s 0%nat) (W 2)) (W 2))
    (len64 (heap s) (tier0 a))); reflexivity.
Qed.

Lemma presize_condition_value a s b : evalC (presizeCondition a) s=Ok b ->
  b=presizeOK (heap s) a (locals s 0%nat).
Proof.
  rewrite presize_condition_form; unfold presizeOK.
  destruct (presizeGate (heap s) a (locals s 0%nat)); cbn [andb];
    [|intro H; inversion H; reflexivity].
  unfold ld64,checked,mapResult,getD; rewrite presize_zero_unsigned.
  destruct (getZ (words (heap s) (tier0 a)) 0) as [v|]; cbn [bind];
    intro H; inversion H; reflexivity.
Qed.

Theorem presize_body_success p k a s r t :
  step p k (presizeBody a) s=Ok (r,t) ->
  r=Returned [W 0] /\ t=State (presizeMem (heap s) a (locals s 0%nat)) (locals s).
Proof.
  unfold presizeBody; cbn [step].
  destruct (evalC (presizeCondition a) s) as [b|err] eqn:Condition; cbn [bind]; [|discriminate].
  pose proof (presize_condition_value a s b Condition) as Value.
  destruct b; cbn [step evalE bind]; unfold presizeMem; rewrite <-Value.
  - rewrite presize_tier_zero.
    destruct (bound (W 0) (words (heap s) (tier0 a))); cbn [bind]; [|discriminate].
    cbn [step evalArgs evalE bind mapResult]; intro H; inversion H; subst r t; split; reflexivity.
  - cbn [step evalArgs evalE bind mapResult]; intro H; inversion H; subst r t; split; [reflexivity|destruct s; reflexivity].
Qed.

Theorem presize_invoke_success p fuel name a n s values t :
  lookup p name=Some (presizeFunction a) ->
  invoke p (exec p fuel) name [n] s=Ok (values,t) ->
  values=[W 0] /\ t=State (presizeMem (heap s) a n) (locals s).
Proof.
  intros Lookup Run; destruct (@invoke_body p (exec p fuel) name (presizeFunction a) [n] s values t Lookup Run)
    as [r [u [Body [Values State]]]].
  destruct fuel as [|fuel]; [discriminate|].
  destruct (@presize_body_success p (exec p fuel) a (AguaL.State (heap s) (localsInit [n])) r u Body)
    as [R U']; subst r u; cbn [retVal heap locals localsInit nth] in *; split; assumption.
Qed.

Print Assumptions presize_invoke_success.
End AguaLConsPresize.
