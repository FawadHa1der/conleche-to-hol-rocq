(** Truncating a nested progress stack only weakens the index-occurrence
    guard. The successful instantiation and its universe comparison remain
    the same executed operations at the smaller query depth. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity LevelCompare.
Unset Implicit Arguments.
Module NestedInstantiationDepth.
Import BlockInstallation BlockPositivity.
Local Opaque UniverseCompare.isEquiv UniverseCompare.leq.
Lemma occurrence:forall e names lo hi lower,lower<=hi->
  nestOcc names lo hi e=false->nestOcc names lo lower e=false.
Proof.
  induction e;intros names lo hi lower bound free;cbn[nestOcc]in *;try exact free;try reflexivity.
  - apply andb_false_iff in free as[before|after];apply andb_false_iff;[left;exact before|right].
    apply Nat.ltb_ge;apply Nat.ltb_ge in after;lia.
  - apply orb_false_iff in free as[ha hb];apply orb_false_iff;split;[eapply IHe1|eapply IHe2];eassumption.
  - apply orb_false_iff in free as[ha hb];apply orb_false_iff;split;[eapply IHe1|eapply IHe2];eassumption.
  - apply orb_false_iff in free as[ha hb];apply orb_false_iff;split;[eapply IHe1|eapply IHe2];eassumption.
  - apply orb_false_iff in free as[hab hc];apply orb_false_iff in hab as[ha hb].
    repeat rewrite orb_false_iff;repeat split;[eapply IHe1|eapply IHe2|eapply IHe3];eassumption.
  - eapply IHe;eassumption.
Qed.
Lemma occurrences:forall es names lo hi lower,lower<=hi->
  existsb(nestOcc names lo hi)es=false->existsb(nestOcc names lo lower)es=false.
Proof.
  induction es as[|e es ih];intros names lo hi lower bound free;[reflexivity|].
  cbn[existsb]in *;apply orb_false_iff in free as[head tail];apply orb_false_iff;split.
  - exact(occurrence e names lo hi lower bound head).
  - exact(ih names lo hi lower bound tail).
Qed.
Theorem instantiate:forall ctx hi lower key ni ty,lower<=hi->
  nestInstType ctx hi key=ret(ni,ty)->nestInstType ctx lower key=ret(ni,ty).
Proof.
  intros ctx hi lower key ni ty bound run;unfold nestInstType in *.
  apply bind_ok in run as[cv[found run]];rewrite found;cbn[bind ret].
  apply bind_ok in run as[[][arity run]];rewrite arity;cbn[bind ret].
  apply bind_ok in run as[[][strip run]];rewrite strip;cbn[bind ret].
  apply bind_ok in run as[tail[body run]];rewrite body;cbn[bind ret].
  apply bind_ok in run as[s[sort run]];rewrite sort;cbn[bind ret].
  apply bind_ok in run as[[][free run]];apply guard_ok in free as[free _];apply negb_true_iff in free.
  pose proof(occurrences(fst(InductiveBlocks.piBinders tail))(ctxNames ctx)(ctxNumParams ctx)hi lower bound free)as low.
  rewrite low;cbn[guard bind ret];exact run.
Qed.
Theorem stack:forall ctx prog ds key ni ty,
  nestInstType ctx(hiAt ctx(length prog))key=ret(ni,ty)->
  nestInstType ctx(hiAt ctx(length(nestWalkStack ctx prog ds)))key=ret(ni,ty).
Proof.
  intros ctx prog ds key ni ty run;apply(instantiate ctx(hiAt ctx(length prog)));[|exact run].
  unfold nestWalkStack;destruct(rootParams ctx ds);cbn[length];unfold hiAt;lia.
Qed.
End NestedInstantiationDepth.
Print Assumptions NestedInstantiationDepth.stack.
