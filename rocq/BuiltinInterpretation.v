(** Connection of pinned built-in syntax to its constructed values.
    These lemmas concern the actual de Bruijn signatures, not a parallel
    handwritten type assumed to be their interpretation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Omega NatModel Quotient
  Syntax Denotes Semantics BasisSyntax.
Import ListNotations.
Set Implicit Arguments.
Module BuiltinInterpretation.
Module B := BasisSyntax.
Module N := NatValues.
Section Nat.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (cval : Name -> (Name -> nat) -> V).
Hypothesis find_nat : Env_find env natName = Some B.natRaw.
Hypothesis find_zero : Env_find env natZeroName = Some B.natZeroRaw.
Hypothesis find_succ : Env_find env natSuccName = Some B.natSuccRaw.
Hypothesis val_nat : forall psi, cval natName psi = Ordinals.omega C M.
Hypothesis val_zero : forall psi, cval natZeroName psi = P.empty C M.
Hypothesis val_succ : forall psi, cval natSuccName psi = @N.natSuccV V C M H.

Lemma nat_type_interp : forall phi rho,
  interp cval env phi rho (cv_type (toConstantVal B.natRaw)) = typeU 1.
Proof. reflexivity. Qed.
Lemma natZero_type_interp : forall phi rho,
  interp cval env phi rho (cv_type (toConstantVal B.natZeroRaw)) = Ordinals.omega C M.
Proof.
  intros; cbn [B.natZeroRaw B.natT toConstantVal cv_type interp].
  rewrite find_nat; apply val_nat.
Qed.
Lemma natSucc_type_interp : forall phi rho,
  interp cval env phi rho (cv_type (toConstantVal B.natSuccRaw)) =
    piV (Ordinals.omega C M) (fun _ => Ordinals.omega C M).
Proof.
  intros; cbn [B.natSuccRaw B.natT toConstantVal cv_type interp].
  rewrite find_nat, !val_nat; reflexivity.
Qed.
Lemma natRec_type_interp : forall phi rho,
  interp cval env phi rho (cv_type (toConstantVal B.natRecRaw)) = @N.natRecType V C M H (phi uParamName).
Proof.
  intros phi rho; cbn [B.natRecRaw B.natRecMotive B.natRecSucc B.natT
    B.u toConstantVal cv_type interp Level_eval push].
  rewrite find_nat, find_zero, find_succ, !val_nat, !val_zero, !val_succ.
  unfold N.natRecType, N.natMotiveSpace, N.natStepSpace.
  apply (@piV_congr V ST); intros motive hm.
  apply (@piV_congr V ST); intros z hz.
  assert (he : piV (Ordinals.omega C M)
      (fun n => piV (app motive n) (fun _ => app motive (app (@N.natSuccV V C M H) n))) =
    piV (Ordinals.omega C M)
      (fun n => piV (app motive n) (fun _ => app motive (Ordinals.vsucc C n)))).
  { apply (@piV_congr V ST); intros n hn.
    apply (@piV_congr V ST); intros ih hih.
    f_equal. exact (@N.natSuccV_app V C M H n hn). }
  rewrite he; reflexivity.
Qed.
Theorem natRec_value_in_pinned_type : forall phi rho,
  @N.natRecV V C M H (phi uParamName) ∈ˢ interp cval env phi rho (cv_type (toConstantVal B.natRecRaw)).
Proof. intros; rewrite natRec_type_interp; apply N.natRecV_mem. Qed.
Theorem natSucc_value_in_pinned_type : forall phi rho,
  @N.natSuccV V C M H ∈ˢ interp cval env phi rho (cv_type (toConstantVal B.natSuccRaw)).
Proof. intros; rewrite natSucc_type_interp; apply N.natSuccV_mem. Qed.
Theorem natZero_value_in_pinned_type : forall phi rho,
  P.empty C M ∈ˢ interp cval env phi rho (cv_type (toConstantVal B.natZeroRaw)).
Proof. intros; rewrite natZero_type_interp; apply (Ordinals.empty_mem_omega M H). Qed.
End Nat.
End BuiltinInterpretation.
Print Assumptions BuiltinInterpretation.natRec_value_in_pinned_type.
