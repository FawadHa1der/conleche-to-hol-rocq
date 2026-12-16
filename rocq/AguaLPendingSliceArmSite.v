(** Apply the promotion proof at the site of an actual control update.
    The residual condition names only the parser families. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSlicePromote
  AguaLPendingSliceBinary.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceBounds AguaLPendingSliceGuards.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceArmSite.
Local Opaque W U abiFuelM exec invoke.
Lemma reached fuel initial owner k c s :
  site fuel initial owner k c s -> owner = "pls_arm" -> Safe k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Pick.
  - discriminate Pick.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid Prefix).
  - destruct b; [exact (proj1 (IH Pick))|exact (proj2 (IH Pick))].
  - exact (silent _ _ _ (IH Pick)).
  - exact (IH Pick).
  - subst name. exact (AguaLPendingSlicePromote.arm _ _ _ Lookup).
Qed.
Theorem arm fuel initial owner k b d s x y :
  owner = "pls_arm" ->
  site fuel initial owner (Datatypes.S k) (St64 1 (Const (W 0)) (Binary BAdd b d)) s ->
  evalE b s = Ok x -> evalE d s = Ok y -> Capacity (heap s) -> Reserved (heap s) x y.
Proof.
  intros Pick Path Base Count.
  exact (reached _ _ _ _ _ _ Path Pick b d x y eq_refl Base Count).
Qed.
Theorem remaining input pins :
  (forall fuel initial owner k b d s x y,
    AguaLPendingSliceBinary.remaining owner = true -> owner <> "pls_arm" ->
    site fuel initial owner (Datatypes.S k) (St64 1 (Const (W 0)) (Binary BAdd b d)) s ->
    evalE b s = Ok x -> evalE d s = Ok y -> Capacity (heap s) -> Reserved (heap s) x y) ->
  AguaLPendingSliceBinary.Remaining input pins.
Proof.
  intros Parsed owner k b d s x y Pick Path Base Count.
  destruct (String.eqb owner "pls_arm") eqn:Test.
  - apply String.eqb_eq in Test. exact (arm _ _ _ _ _ _ _ _ _ Test Path Base Count).
  - assert (NotArm : owner <> "pls_arm").
    { intro Same. subst owner. discriminate Test. }
    exact (Parsed _ _ _ _ _ _ _ _ _ Pick NotArm Path Base Count).
Qed.
End AguaLPendingSliceArmSite.
Print Assumptions AguaLPendingSliceArmSite.arm AguaLPendingSliceArmSite.remaining.
