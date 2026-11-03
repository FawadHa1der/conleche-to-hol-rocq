(** Source-local facts for a sequence of initialized parameter slots. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLCompileContext AguaLRegisterParameters.
Import ListNotations X64Words X64 AguaLCompileContext AguaLRegisterParameters.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLParameterState.
Lemma setLocs_heap s xs vs : AguaL.heap (AguaL.setLocs s xs vs)=AguaL.heap s.
Proof. revert s vs; induction xs; intros s vs; [reflexivity|cbn [AguaL.setLocs]; rewrite IHxs; reflexivity]. Qed.
Lemma setLocs_outside s xs vs x : ~In x xs -> AguaL.locals (AguaL.setLocs s xs vs) x=AguaL.locals s x.
Proof.
  revert s vs; induction xs as [|y xs IH]; intros s vs Not; [reflexivity|].
  cbn [AguaL.setLocs]; rewrite IH; [|intros X; apply Not; now right].
  cbn [AguaL.setLoc AguaL.locals]; destruct (Nat.eqb x y) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply Not; now left|reflexivity].
Qed.
Lemma setLocs_sequence s i vs j : j<length vs ->
  AguaL.locals (AguaL.setLocs s (seq i (length vs)) vs) (i+j)=nth j vs (W 0%Z).
Proof.
  revert s i j; induction vs as [|v vs IH]; intros s i j Bound; [cbn in Bound; lia|].
  cbn [length seq AguaL.setLocs hd tl]; destruct j as [|j].
  - rewrite Nat.add_0_r,setLocs_outside.
    + cbn [AguaL.setLoc AguaL.locals nth]; rewrite Nat.eqb_refl; reflexivity.
    + intro X; apply in_seq in X; lia.
  - replace (i+Datatypes.S j) with (Datatypes.S i+j) by lia; apply IH; cbn in Bound. apply Nat.succ_lt_mono. exact Bound.
Qed.
Lemma parameterSource_heap l i d rs : AguaL.heap (parameterSource l i d rs)=AguaL.heap l.
Proof. unfold parameterSource; apply setLocs_heap. Qed.
Lemma parameterSource_value l i d rs j : j<length rs ->
  AguaL.locals (parameterSource l i d rs) (i+j)=nth j (map (regs d) rs) (W 0%Z).
Proof.
  intro J; unfold parameterSource; replace (length rs) with (length (map (regs d) rs)) by apply length_map.
  apply setLocs_sequence; rewrite length_map; exact J.
Qed.
Lemma parameterSource_values l d rs vs : length rs=length vs ->
  (forall j r,nth_error rs j=Some r -> regs d r=nth j vs (W 0%Z)) ->
  forall j,j<length vs -> AguaL.locals (parameterSource l 0 d rs) j=AguaL.localsInit vs j.
Proof.
  intros Len Values j J; unfold AguaL.localsInit; change j with (0+j) at 1.
  rewrite parameterSource_value; [|lia].
  destruct (nth_error rs j) as [r|] eqn:E.
  - assert (EM: nth_error (map (regs d) rs) j=Some (regs d r)).
    { rewrite nth_error_map,E; reflexivity. }
    rewrite (@nth_error_nth word (map (regs d) rs) j (regs d r) (W 0%Z) EM); apply Values; exact E.
  - apply nth_error_None in E; lia.
Qed.
End AguaLParameterState.
