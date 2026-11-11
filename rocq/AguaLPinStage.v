(** Successful pb_check establishes the complete ROM prefix of the input
    pin bytes and leaves the source memory unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLPinPrefix AguaLPinLoop.
Import ListNotations X64Words AguaL AguaLStage AguaLPinPrefix AguaLPinLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPinStage.

Lemma prefix_from_nth {A : Type} (xs ys : list A) :
  (forall n, (n<List.length ys)%nat -> nth_error xs n=nth_error ys n) ->
  xs=ys++skipn (List.length ys) xs.
Proof.
  revert xs; induction ys as [|y ys IH]; intros xs Agree; [reflexivity|].
  destruct xs as [|x xs].
  - specialize (Agree 0%nat ltac:(cbn; lia)); discriminate.
  - assert (Same:x=y) by (specialize (Agree 0%nat ltac:(cbn; lia)); cbn in Agree; congruence).
    subst x; cbn [List.length skipn app]; f_equal; apply IH.
    intros n Bound; exact (Agree (Datatypes.S n) ltac:(cbn; lia)).
Qed.

Lemma prefix_from_getZ (xs ys : list byte) :
  (forall j, 0<=j<Z.of_nat (List.length ys) -> getZ xs j=getZ ys j) ->
  xs=ys++skipn (List.length ys) xs.
Proof.
  intro Agree; apply prefix_from_nth; intros n Bound.
  rewrite <-!getZ_nat; apply Agree; lia.
Qed.

Theorem pin_body_success p fuel a data s r t :
  Z.of_nat (List.length data)<wordModulus -> locals s 0=W 0 ->
  step p (exec p fuel) (pinBody a data) s=Ok (r,t) ->
  r=Returned [W 0] /\ heap t=heap s /\
  bytes (heap s) a=data++skipn (List.length data) (bytes (heap s) a).
Proof.
  intros Fit Initial Run; unfold pinBody in Run; cbn [step guard] in Run.
  destruct (evalC (Compare Ult (Len8 a) (Const (W (Z.of_nat (List.length data))))) s) as [b|err] eqn:Size;
    cbn [bind] in Run; [|discriminate].
  destruct b; cbn [step evalE bind] in Run; [discriminate|].
  destruct (step p (exec p fuel) (pinLoop a data) s) as [[signal mid]|err] eqn:Loop;
    cbn [bind] in Run; [|discriminate].
  assert (Index:U (locals s 0)<=Z.of_nat (List.length data)).
  { rewrite Initial; change (0<=Z.of_nat (List.length data)); lia. }
  destruct (@pin_loop_success p (Datatypes.S fuel) a data s signal mid Fit Index Loop)
    as [Normal [Memory Range]].
  subst signal; cbn [step evalArgs evalE bind] in Run; inversion Run; subst r t.
  split; [reflexivity|split; [exact Memory|]].
  apply prefix_from_getZ; intros j Bound; apply Range.
  rewrite Initial; change (0<=j<Z.of_nat (List.length data)); exact Bound.
Qed.

Theorem pin_invoke_success p name a data fuel s values t :
  lookup p name=Some (pinFunction a data) -> Z.of_nat (List.length data)<wordModulus ->
  invoke p (exec p fuel) name [] s=Ok (values,t) ->
  values=[W 0] /\ heap t=heap s /\ locals t=locals s /\
  bytes (heap s) a=data++skipn (List.length data) (bytes (heap s) a).
Proof.
  intros Lookup Fit Run.
  destruct (@invoke_body p (exec p fuel) name (pinFunction a data) [] s values t Lookup Run)
    as [r [u [Body [Values State]]]].
  destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (pinBody a data) (AguaL.State (heap s) (localsInit []))=Ok (r,u)) in Body.
  destruct (@pin_body_success p fuel a data (AguaL.State (heap s) (localsInit [])) r u Fit eq_refl Body)
    as [Signal [Memory Prefix]].
  subst r t; cbn [heap locals retVal] in *; split; [exact Values|].
  split; [exact Memory|split; [reflexivity|exact Prefix]].
Qed.

Print Assumptions pin_invoke_success.
End AguaLPinStage.
