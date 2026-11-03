(** Regression certificates for actual built-in declaration installation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Semantics BasisSyntax Frontend NatInstall.
Import ListNotations.
Module B := BasisSyntax.
Example nat_installs_complete_block :
  checkDecl 100 ModeVerified Env_empty (DeclBasis BasisNat) = inr (B.natInstalledEnv Env_empty).
Proof. reflexivity. Qed.
Example nat_cached_installs_same_block :
  installDeclStep ModeVerified Env_empty (DeclBasis BasisNat) = inr (B.natInstalledEnv Env_empty, PCNone).
Proof. reflexivity. Qed.
Example nat_installed_lookup :
  let env := B.natInstalledEnv Env_empty in
  Env_find env natName = Some B.natRaw /\
  Env_find env natZeroName = Some B.natZeroRaw /\
  Env_find env natSuccName = Some B.natSuccRaw /\
  Env_find env natRecName = Some B.natRecRaw.
Proof. repeat split; reflexivity. Qed.
Example nat_existing_ctor_rejected :
  checkDecl 100 ModeVerified (B.addConstant B.natSuccRaw Env_empty) (DeclBasis BasisNat) =
    inl (ErrAlreadyDeclared natSuccName).
Proof. reflexivity. Qed.
Example nat_existing_recursor_rejected :
  installDeclStep ModeVerified (B.addConstant B.natRecRaw Env_empty) (DeclBasis BasisNat) =
    inl (ErrAlreadyDeclared natRecName).
Proof. reflexivity. Qed.
Example nat_literal_typechecks :
  inferType 100 (B.natInstalledEnv Env_empty) [] (ELit (LitNat 3)) = Some B.natT.
Proof. vm_compute; reflexivity. Qed.
Example nat_rec_is_not_a_definition : const_value B.natRecRaw = None.
Proof. reflexivity. Qed.
Example unapplied_nat_rec_does_not_unfold :
  whnf 100 (B.natInstalledEnv Env_empty) (EConst natRecName [LSucc LZero]) =
    EConst natRecName [LSucc LZero].
Proof. reflexivity. Qed.

Definition eqPinnedEnv := B.addConstant eqCI Env_empty.
Example quot_installs_complete_block :
  checkDecl 100 ModeVerified eqPinnedEnv (DeclBasis BasisQuot) = inr (B.quotInstalledEnv eqPinnedEnv).
Proof. vm_compute; reflexivity. Qed.
Example quot_cached_installs_same_block :
  installDeclStep ModeVerified eqPinnedEnv (DeclBasis BasisQuot) = inr (B.quotInstalledEnv eqPinnedEnv, PCNone).
Proof. vm_compute; reflexivity. Qed.
Example quot_requires_exact_eq_pin :
  checkDecl 100 ModeVerified Env_empty (DeclBasis BasisQuot) = inl ErrUnsupported /\
  checkDecl 100 ModeVerified
    (B.addConstant (CIInd (mkConstantVal eqName [uParamName] eqType) defaultCaps) Env_empty)
    (DeclBasis BasisQuot) = inl ErrUnsupported.
Proof. vm_compute; split; reflexivity. Qed.
Example quot_stored_rule_counts :
  match Env_find (B.quotInstalledEnv eqPinnedEnv) quotLiftName with
  | Some (CIRec _ mi rp [rl]) => mi = 5 /\ rp = 5 /\ rr_ctorParams rl = 2
  | _ => False end.
Proof. repeat split; reflexivity. Qed.
Example quot_sound_is_installed :
  Env_find (B.quotInstalledEnv eqPinnedEnv) quotSoundName = Some B.quotSoundRaw.
Proof. reflexivity. Qed.
Example quot_existing_lift_rejected :
  checkDecl 100 ModeVerified (B.addConstant B.quotLiftStored eqPinnedEnv) (DeclBasis BasisQuot) =
    inl (ErrAlreadyDeclared quotLiftName).
Proof. vm_compute; reflexivity. Qed.

Example eq_installs_complete_block :
  checkDecl 100 ModeVerified Env_empty (DeclBasis BasisEq) = inr (B.eqInstalledEnv Env_empty).
Proof. reflexivity. Qed.
Example eq_cached_installs_same_block :
  installDeclStep ModeVerified Env_empty (DeclBasis BasisEq) = inr (B.eqInstalledEnv Env_empty, PCNone).
Proof. reflexivity. Qed.
Example eq_stored_rule_bits :
  match Env_find (B.eqInstalledEnv Env_empty) eqRecName with
  | Some (CIRec _ mi rp [rl]) => mi = 5 /\ rp = 4 /\ rr_ctorParams rl = 2 /\ rr_k rl = true
  | _ => False end.
Proof. repeat split; reflexivity. Qed.
Example eq_existing_refl_rejected :
  checkDecl 100 ModeVerified (B.addConstant B.eqReflRaw Env_empty) (DeclBasis BasisEq) =
    inl (ErrAlreadyDeclared eqReflName).
Proof. reflexivity. Qed.
Example eq_recursor_signature_typechecks :
  checkClosedType 150 (B.eqInstalledEnv Env_empty) (cv_type (toConstantVal B.eqRecStored)) = true.
Proof. vm_compute; reflexivity. Qed.

Example false_installs_eliminator :
  checkDecl 100 ModeVerified Env_empty (DeclBasis BasisFalse) = inr (B.falseInstalledEnv Env_empty).
Proof. reflexivity. Qed.
Example empty_installs_eliminator :
  installDeclStep ModeVerified Env_empty (DeclBasis BasisEmpty) = inr (B.emptyInstalledEnv Env_empty, PCNone).
Proof. reflexivity. Qed.
Example false_existing_recursor_rejected :
  checkDecl 100 ModeVerified (B.addConstant B.falseRecRaw Env_empty) (DeclBasis BasisFalse) =
    inl (ErrAlreadyDeclared falseRecName).
Proof. reflexivity. Qed.
Example full_prelude_installs_all_sixteen_constants :
  match checkDecls ModeVerified (mkNatOpPinSet 0 (ESort LZero) (ESort LZero)) builtinPreludeDecls with
  | inr env => length (env_consts env) = 16
  | inl _ => False end.
Proof. vm_compute; reflexivity. Qed.
