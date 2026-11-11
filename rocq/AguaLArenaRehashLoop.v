(** Successful execution of the complete deferred-range loop, including every
    displacement chain and its actual abort budget. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaRehashModel AguaLArenaRehashCode AguaLArenaRehashStep.
Import X64Words AguaL AguaLArenaRehashModel AguaLArenaRehashCode AguaLArenaRehashStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaRehashLoop.
Definition rehashAt sa kind upper s := rehash kind (tierA sa (locals s 0)) (locals s 1)
  (locals s 5) (locals s 14) (locals s 3) (locals s upper) (locals s 8) (heap s).
Local Opaque U W add mul.
Lemma rehash_end_frame upper s t : RangeEnd upper -> RehashFrame s t -> locals t upper=locals s upper.
Proof. intros [End|End] Frame; subst upper; apply Frame; discriminate. Qed.
Lemma rehash_step_model sa kind upper s t : RangeEnd upper -> U (locals s 3)<U (locals s upper) ->
  rehashSlotAt sa kind s=Some (heap t,locals t 8) -> locals t 3=add (locals s 3) (W 1) ->
  RehashFrame s t -> rehashAt sa kind upper s=rehashAt sa kind upper t.
Proof.
  intros End More Slot Counter Frame; unfold rehashAt at 1; rewrite rehash_equation.
  rewrite (proj2 (Z.ltb_lt _ _) More); fold (rehashSlotAt sa kind s); rewrite Slot.
  unfold rehashAt; rewrite Counter,(rehash_end_frame upper s t End Frame).
  rewrite (Frame 0%nat),(Frame 1%nat),(Frame 5%nat),(Frame 14%nat) by discriminate; reflexivity.
Qed.
Theorem rehash_loop_success p fuel sa kind upper s r t : RangeEnd upper ->
  exec p fuel (rehashLoop sa kind upper) s=Ok (r,t) ->
  r=Normal /\ rehashAt sa kind upper s=Some (heap t,locals t 8) /\
  U (locals t upper)<=U (locals t 3) /\ RehashFrame s t.
Proof.
  intro End; revert s r t; induction fuel as [|fuel IH]; intros s r t Run; [discriminate|].
  change (step p (exec p fuel) (rehashLoop sa kind upper) s=Ok (r,t)) in Run.
  cbn [rehashLoop step evalC evalE evalCmp bind] in Run.
  destruct (U (locals s 3)<?U (locals s upper)) eqn:More; cbn [bind] in Run.
  - apply Z.ltb_lt in More.
    destruct (step p (exec p fuel) (rehashBody sa kind) s) as [[signal mid]|err] eqn:Body;
      cbn [bind] in Run; [|discriminate].
    destruct (rehash_body_success p fuel sa kind s signal mid Body) as [Signal [Slot [Counter Frame]]]; subst signal.
    change (exec p fuel (rehashLoop sa kind upper) mid=Ok (r,t)) in Run.
    destruct (IH _ _ _ Run) as [Signal [Model [Done Last]]].
    split; [exact Signal|]; split.
    + rewrite (rehash_step_model sa kind upper s mid End More Slot Counter Frame); exact Model.
    + split; [exact Done|]; unfold RehashFrame in *; intros; rewrite Last,Frame by assumption; reflexivity.
  - apply Z.ltb_ge in More; inversion Run; subst r t; split; [reflexivity|]; split.
    + unfold rehashAt; rewrite rehash_equation,(proj2 (Z.ltb_ge _ _) More); reflexivity.
    + split; [exact More|]; unfold RehashFrame; reflexivity.
Qed.
Print Assumptions rehash_loop_success.
End AguaLArenaRehashLoop.
