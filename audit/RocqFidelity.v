(** Concrete counterexamples to full upstream fidelity.
    These tests establish limitations of the current definitions;
    they do not modify or repair the port. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend MainTheorem Tests.
Import ListNotations.

(** {"ie":0,"sort":0} is a basic lean4export expression record. *)
Definition sortRecord : list nat :=
  [123;34;105;101;34;58;48;44;34;115;111;114;116;34;58;48;125].

Example audit_sort_record_rejected :
  scanLine sortRecord = inl ErrParseError.
Proof. vm_compute. reflexivity. Qed.

(** {"in":1,"str":{"pre":0,"str":"True"}} *)
Definition trueNameRecord : list nat :=
  [123;34;105;110;34;58;49;44;34;115;116;114;34;58;123;34;112;114;
   101;34;58;48;44;34;115;116;114;34;58;34;84;114;117;101;34;125;125].

Example audit_ordinary_name_rejected :
  scanLine trueNameRecord = inl ErrParseError.
Proof. vm_compute. reflexivity. Qed.

(** The strings "False" and "1" are different upstream names but
    collide in the port's name table, even using different indices. *)
Example audit_false_numeric_name_collision :
  match parseLines StateD_init [line_nameFalse 1; line_nameThm 2 1] with
  | inr st =>
      table_get (st_names st) 1 = Some falseName /\
      table_get (st_names st) 2 = Some falseName
  | inl _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

(** A conventional nullary constructor has type Unit, not a sort-ending
    telescope. The simple inductive-plus-constructor block is unsupported. *)
Definition ordinaryUnitInd : ConstantInfo :=
  CIInd (mkConstantVal unitIndName [] (ESort (LSucc LZero))) defaultCaps.
Definition ordinaryUnitCtor : ConstantInfo :=
  CICtor (mkConstantVal unitCtorName [] (EConst unitIndName [])) 0 0.

Example audit_unit_block_rejected :
  checkDecl defaultFuel ModeVerified Env_empty
    (DeclInd [ordinaryUnitInd; ordinaryUnitCtor] 0) = inl ErrUnsupported.
Proof. vm_compute. reflexivity. Qed.

Example audit_unit_constructor_fails_sort_telescope :
  checkSortTele defaultFuel (mkEnv [ordinaryUnitInd] [])
    (EConst unitIndName []) = false.
Proof. vm_compute. reflexivity. Qed.

Example audit_prelude_has_no_nat_constructors :
  match checkDecls ModeVerified defaultPins builtinPreludeDecls with
  | inr env =>
      Env_find env natZeroName = None /\
      Env_find env natSuccName = None /\
      inferType 20 env [] (ELit (LitNat 0)) = None
  | inl _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example audit_quot_sound_unsupported :
  checkDecl defaultFuel ModeVerified Env_empty
    (DeclQuot QSound (mkConstantVal (NStr NAnon 999) [] (ESort LZero)))
    = inl ErrUnsupported.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions audit_sort_record_rejected.
Print Assumptions audit_false_numeric_name_collision.
Print Assumptions audit_unit_block_rejected.
Print Assumptions audit_prelude_has_no_nat_constructors.
