(** Complete actual displacement chain: every successful loop agrees with
    the finite abort-aware model and finishes with an unmarked value. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpStep AguaLArenaGrowZeroLoop
  AguaLArenaReinsertInnerModel AguaLArenaReinsertInnerCode AguaLArenaReinsertInnerStep.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpStep AguaLArenaGrowZeroLoop
  AguaLArenaReinsertInnerModel AguaLArenaReinsertInnerCode AguaLArenaReinsertInnerStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertInnerLoop.
Definition innerAt sa kind s := innerChain kind (tierA sa (locals s 0)) (locals s 1) (locals s 5)
  (locals s 14) (locals s 3) (locals s 8) (locals s 9) (heap s).
Local Opaque U W add sub mul.
Lemma inner_chain_step kind a n ob bt i e v m : halfModulus<=U v -> U e<>0 ->
  innerChain kind a n ob bt i e v m=
  match innerProbe kind a n ob bt i m with None=>None | Some j=>
    let placed:=innerPlace a ob i j v m in
    innerChain kind a n ob bt i (sub e (W 1)) (snd placed) (fst placed) end.
Proof.
  intros Marked Budget; unfold innerChain; rewrite decrement_count by exact Budget; cbn [innerFuel].
  rewrite (proj2 (Z.leb_le _ _) Marked); unfold eqb at 1; rewrite zero_unsigned,(proj2 (Z.eqb_neq _ _) Budget); reflexivity.
Qed.
Lemma inner_chain_done kind a n ob bt i e v m : U v<halfModulus ->
  innerChain kind a n ob bt i e v m=Some (m,e).
Proof.
  intro Done; unfold innerChain; destruct (Z.to_nat (U e)); cbn [innerFuel];
    rewrite (proj2 (Z.leb_gt _ _) Done); reflexivity.
Qed.
Lemma inner_step_model sa kind s t j : halfModulus<=U (locals s 9) -> U (locals s 8)<>0 ->
  innerProbeAt sa kind s=Some j -> (heap t,locals t 9)=innerPlaceAt sa s j ->
  locals t 8=sub (locals s 8) (W 1) -> InnerFrame s t -> innerAt sa kind s=innerAt sa kind t.
Proof.
  intros Marked Budget Probe Place Count Frame; unfold innerAt at 1; rewrite inner_chain_step by assumption.
  fold (innerProbeAt sa kind s); rewrite Probe; fold (innerPlaceAt sa s j); rewrite <-Place; cbn [fst snd].
  unfold innerAt; rewrite Count; unfold InnerFrame in Frame.
  rewrite (Frame 0%nat),(Frame 1%nat),(Frame 5%nat),(Frame 14%nat),(Frame 3%nat) by discriminate; reflexivity.
Qed.
Theorem inner_loop_success p fuel sa kind s r t : exec p fuel (innerLoop sa kind) s=Ok (r,t) ->
  r=Normal /\ innerAt sa kind s=Some (heap t,locals t 8) /\
  U (locals t 9)<halfModulus /\ InnerFrame s t.
Proof.
  revert s r t; induction fuel as [|fuel IH]; intros s r t Run; [discriminate|].
  change (step p (exec p fuel) (innerLoop sa kind) s=Ok (r,t)) in Run.
  cbn [innerLoop step evalC evalE evalCmp bind] in Run; rewrite mark_unsigned in Run.
  destruct (halfModulus<=?U (locals s 9)) eqn:Marked; cbn [bind] in Run.
  - apply Z.leb_le in Marked.
    destruct (step p (exec p fuel) (innerBody sa kind) s) as [[signal mid]|err] eqn:Body;
      cbn [bind] in Run; [|discriminate].
    destruct (inner_step_success p fuel sa kind s signal mid Body) as [Budget [Signal [[j [Probe Place]] [Count Frame]]]]; subst signal.
    change (exec p fuel (innerLoop sa kind) mid=Ok (r,t)) in Run.
    destruct (IH _ _ _ Run) as [Signal [Result [Done Last]]].
    split; [exact Signal|]; split; [rewrite (inner_step_model sa kind s mid j Marked Budget Probe Place Count Frame); exact Result|].
    split; [exact Done|]; unfold InnerFrame in *; intros; rewrite Last,Frame by assumption; reflexivity.
  - apply Z.leb_gt in Marked; inversion Run; subst r t; split; [reflexivity|]; split.
    + apply inner_chain_done; exact Marked.
    + split; [exact Marked|]; unfold InnerFrame; reflexivity.
Qed.
Print Assumptions inner_loop_success.
End AguaLArenaReinsertInnerLoop.
