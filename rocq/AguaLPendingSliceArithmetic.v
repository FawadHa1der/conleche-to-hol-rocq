(** In phase A the modulus and GCD calls both return with scratch
    still open. No restriction on the dividend is needed. In particular
    division by zero can return the dividend offset verbatim. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceCursor AguaLPendingSliceFrontier AguaLPendingSliceWrites
  AguaLPendingSliceResidue AguaLPendingSliceSingle AguaLPendingSliceCopies
  AguaLPendingSliceScratch AguaLPendingDriver AguaLPendingScratchPool.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceCursor AguaLPendingSliceFrontier AguaLPendingSliceWrites
  AguaLPendingSliceResidue AguaLPendingSliceSingle AguaLPendingSliceCopies
  AguaLPendingSliceScratch AguaLPendingDriver AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceArithmetic.
Definition highOnly :=
  ["nat_mod_lit";"nat_gcd_lit";"nat_add";"nat_divmod";"nat_land";
   "nat_lor";"nat_mul";"nat_pow";"nat_pred_lit";"nat_shl";"nat_shr";
   "nat_sub";"nat_succ_lit";"nat_xor";"pool_room";"spn_ls";"str_ls1"].
Definition inside name := existsb (String.eqb name) highOnly.
Lemma checked : forallb (fun f => negb (AguaLPendingSliceScratch.outside f)) highOnly = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selected f : inside f = true -> AguaLPendingSliceScratch.outside f = false.
Proof.
  unfold inside. intros Pick. apply existsb_exists in Pick as [name [Member Same]].
  apply String.eqb_eq in Same. subst name.
  pose proof checked as Good. rewrite forallb_forall in Good.
  exact (proj1 (negb_true_iff _) (Good _ Member)).
Qed.
Local Opaque W U abiFuelM exec invoke.
Theorem arithmetic input pins : Arithmetic input pins.
Proof.
  intros owner name out j k s vs t Shape Path Run Off.
  assert (Pick : inside owner = true).
  { destruct Shape as [[-> _]|[-> _]];reflexivity. }
  pose proof (AguaLPendingSliceScratch.returned _ _ _ _ _ _ _ _ _ _ _
    Path (selected _ Pick) Run) as Open.
  exfalso. exact (apart (eq_trans (eq_sym Off) Open)).
Qed.
Lemma scratch_writers fuel initial owner k c s :
  inside owner = true -> site fuel initial owner k c s ->
  Flag (heap s) = W 1.
Proof.
  intros Pick Path. exact (AguaLPendingSliceScratch.opened _ _ _ _ _ _ Path (selected _ Pick)).
Qed.
Definition remaining name := existsb (String.eqb name)
  ["ls_put";"nat_dec";"pls_arm";"pre_ls_put";"pre_nat_dec";"pre_str_put_esc";"str_put_esc"].
Lemma classify owner : writer owner = true -> single owner = false ->
  copies owner = false -> inside owner = false -> remaining owner = true.
Proof.
  unfold writer. intros Pick NotSingle NotCopy NotScratch.
  apply existsb_exists in Pick as [f [Names Same]]. apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction;
    first [reflexivity|discriminate NotSingle|discriminate NotCopy|discriminate NotScratch].
Qed.
Definition Remaining input pins :=
  forall owner k b d s x y,
    remaining owner = true ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k)
      (St64 1 (Const (W 0)) (Binary BAdd b d)) s ->
    evalE b s = Ok x -> evalE d s = Ok y -> Fits s x y.
Theorem room input pins : Remaining input pins -> AguaLPendingSliceWrites.Room input pins.
Proof.
  intro Rest. apply AguaLPendingSliceCopies.room.
  intros owner k b d s x y Allowed NotSingle NotCopy Path Base Count.
  destruct (inside owner) eqn:Pick.
  - intros _ Off. exfalso.
    exact (apart (eq_trans (eq_sym Off) (scratch_writers _ _ _ _ _ _ Pick Path))).
  - exact (Rest _ _ _ _ _ _ _ (classify _ Allowed NotSingle NotCopy Pick) Path Base Count).
Qed.
Theorem ready input pins m n :
  Handoff input pins m n -> Remaining input pins -> Ready m.
Proof.
  intros Hand Other.
  exact (AguaLPendingSliceResidue.ready _ _ _ _ Hand
    (targets _ _ (room input pins Other)) (arithmetic _ _)).
Qed.
End AguaLPendingSliceArithmetic.
Print Assumptions AguaLPendingSliceScratch.check AguaLPendingSliceScratch.closed
  AguaLPendingSliceScratch.entry AguaLPendingSliceScratch.reached
  AguaLPendingSliceScratch.opened AguaLPendingSliceScratch.returned
  AguaLPendingSliceArithmetic.arithmetic AguaLPendingSliceArithmetic.scratch_writers
  AguaLPendingSliceArithmetic.classify AguaLPendingSliceArithmetic.room
  AguaLPendingSliceArithmetic.ready.
