(** Concrete result relation for exit conversion: a normal callee state
    invokes the supplied continuation; an exit assigns its result values. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLInlineShift AguaLInlineState AguaLInlineLowerFrame.
Import ListNotations AguaL AguaLInlineShift AguaLInlineState AguaLInlineLowerFrame.
Set Implicit Arguments.
Module AguaLInlineConversionPost.
Definition Converted o caller xs (continuation:state->result (signal*state)) (source target:result (signal*state)) :=
  match source with
  | Error err=>target=Error err
  | Ok (Normal,s)=>exists t,ShiftFrame o caller s t /\ target=continuation t
  | Ok (r,s)=>exists t,ShiftFrame o (setLocs caller xs (retVal r)) s t /\ target=Ok (Normal,t)
  end.
Lemma shift_frame_lower_sets o caller s t xs vs :
  (forall x,In x xs -> x<o) -> ShiftFrame o caller s t ->
  ShiftFrame o (setLocs caller xs vs) s (setLocs t xs vs).
Proof.
  revert caller t vs; induction xs as [|x xs IH]; intros caller t vs Low Rel; [exact Rel|].
  cbn [setLocs]; apply IH.
  - intros y Member; apply Low; right; exact Member.
  - apply shift_frame_lower_set; [apply Low; left; reflexivity|exact Rel].
Qed.
Lemma converted_exit_continuation o caller xs K L source target :
  (forall s,source<>Ok (Normal,s)) -> Converted o caller xs K source target -> Converted o caller xs L source target.
Proof.
  destruct source as [[r s]|err]; [destruct r|]; cbn [Converted]; try tauto.
  intros Bad H; exfalso; apply (Bad s); reflexivity.
Qed.
Lemma converted_sequence o caller xs K B p k a b s target :
  Converted o caller xs B (step p k a s) target ->
  (forall u v,ShiftFrame o caller u v -> Converted o caller xs K (step p k b u) (B v)) ->
  Converted o caller xs K (step p k (Seq a b) s) target.
Proof.
  cbn [step]; destruct (step p k a s) as [[r u]|err]; [destruct r|]; cbn [bind Converted]; try tauto.
  intros [v [Rel ->]] Next; apply Next; exact Rel.
Qed.
Print Assumptions converted_sequence.
End AguaLInlineConversionPost.
