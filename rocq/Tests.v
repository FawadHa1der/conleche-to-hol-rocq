(** * Tests.v: Executable Test Suite for the Rocq Port of ConLeche
    Demonstrates and tests every layer of the port by computation (`vm_compute`)
    and theorem instantiation:
    1. Syntactic universe level normalization (`Level_simplify`, `Level_isEquiv`)
    2. Application spine decomposition (`mkAppN`, `getAppFn`, `getAppArgs`) and `whnf`
    3. Executable `inferType` and `isDefEq` (literals, `DefEq_lamConst`, `DefEq_proofIrrel`)
    4. Multi-digit decimal ASCII `natToAscii`/`parseNat` and `lean4export` NDJSON `scanLine`
    5. Valid declaration stream acceptance (`checkDecls ModeVerified`) & `model_exists`
    6. End-to-end `False` theorem rejection (`runPipeline` and `no_False_declaration`)
*)

From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory.
From ConLeche Require Import Syntax.
From ConLeche Require Import Denotes.
From ConLeche Require Import Semantics.
From ConLeche Require Import Kernel.
From ConLeche Require Import Frontend.
From ConLeche Require Import MainTheorem.
From ConLeche Require Import CoreLiterals LiteralSound BasisSyntax.

Import ListNotations.

(** ** 1. Syntactic Universe Level Normalization & Equivalence Tests *)

Example test_level_simplify_max_zero :
  Level_simplify (LMax LZero (LSucc (LParam uParamName))) = LSucc (LParam uParamName).
Proof. vm_compute. reflexivity. Qed.

Example test_level_simplify_imax_zero :
  Level_simplify (LIMax (LParam uParamName) (LMax LZero LZero)) = LZero.
Proof. vm_compute. reflexivity. Qed.

Example test_level_isEquiv :
  Level_isEquiv (LMax LZero (LSucc (LParam uParamName))) (LSucc (LParam uParamName)) = true /\
  Level_isEquiv (LIMax (LParam uParamName) LZero) LZero = true /\
  Level_isEquivList [LMax LZero LZero; LIMax (LParam uParamName) LZero] [LZero; LZero] = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** ** 2. Application Spine Decomposition & `whnf` Reduction Tests *)

Example test_spine_roundtrip :
  let e := EApp (EApp (EApp (EConst eqName [LZero]) (ESort LZero)) (EBVar 0)) (EBVar 1) in
  getAppFn e = EConst eqName [LZero] /\
  getAppArgs e = [ESort LZero; EBVar 0; EBVar 1] /\
  mkAppN (getAppFn e) (getAppArgs e) = e.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** Beta + Zeta reduction: `(fun P : Prop => let Q : Prop := P in Q) (ESort LZero)` -> `ESort LZero` *)
Example test_whnf_beta_zeta :
  let term :=
    EApp
      (ELam (ESort (LSucc LZero))
        (ELet (ESort (LSucc LZero)) (EBVar 0) (EBVar 0)))
      (ESort LZero) in
  whnf 20 Env_empty term = ESort LZero.
Proof. vm_compute. reflexivity. Qed.

(** ** 3. Executable Type Inference & Definitional Equality Tests *)

(** Infer the universe of `eqType` (`forall (A : Sort u), A -> A -> Prop`) *)
Example test_infer_eqType :
  inferType 20 Env_empty [] eqType =
  Some (ESort (LIMax (LSucc (LParam uParamName)) (LIMax (LParam uParamName) (LIMax (LParam uParamName) (LSucc LZero))))).
Proof. vm_compute. reflexivity. Qed.

(** `DefEq_lamConst` / Prop-eta: two constant lambdas over the same domain are definitionally equal *)
Example test_isDefEq_lamConst :
  let lam1 := ELam (ESort LZero) (ESort LZero) in
  let lam2 := ELam (ESort LZero) (EApp (ELam (ESort (LSucc LZero)) (EBVar 0)) (ESort LZero)) in
  isDefEq 20 Env_empty [] lam1 lam2 = true.
Proof. vm_compute. reflexivity. Qed.

(** `DefEq_proofIrrel`: any two proofs `p1, p2 : P` of a proposition `P : Prop` are definitionally equal *)
Example test_isDefEq_proofIrrel :
  let gamma := [EBVar 1; EBVar 0; ESort LZero] in
  (* In context `[h2 : P; h1 : P; P : Prop]`, `EBVar 0` (`h2`) and `EBVar 1` (`h1`) both have type `P : Prop` *)
  isDefEq 20 Env_empty gamma (EBVar 0) (EBVar 1) = true.
Proof. vm_compute. reflexivity. Qed.

(** ** 4. Multi-Digit Decimal ASCII `natToAscii` / `parseNat` & NDJSON `scanLine` Tests *)

Example test_natToAscii_multiDigit :
  natToAscii 0 = [48] /\
  natToAscii 7 = [55] /\
  natToAscii 10 = [49; 48] /\
  natToAscii 42 = [52; 50] /\
  natToAscii 256 = [50; 53; 54].
Proof. vm_compute. repeat split; reflexivity. Qed.

Example test_parseNat_multiDigit :
  parseNat (natToAscii 256 ++ [44; 34]) = Some (256, [44; 34]) /\
  parseNat (natToAscii 42 ++ [125]) = Some (42, [125]).
Proof. vm_compute. split; reflexivity. Qed.

Example test_scanLine_multiDigit :
  scanLine (line_nameFalse 123) = inr (LRNameStr 123 0 [70; 97; 108; 115; 101]) /\
  scanLine (line_constFalse 234 123) = inr (LRExprConst 234 123 []) /\
  scanLine (line_nameThm 345 456) = inr (LRNameStr 345 0 [52; 53; 54]) /\
  scanLine (line_thm 345 234 111) = inr (LRDeclThm 345 234 111).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** ** 5. Valid Declaration Stream Acceptance & Model Existence Test *)

(** Custom names for a valid user declaration stream *)
Definition idPropName : Name := NStr NAnon [50; 48; 48].
Definition unitIndName : Name := NStr NAnon [50; 48; 49].
Definition unitCtorName : Name := NStr NAnon [50; 48; 50].
Definition unitRecName : Name := NStr NAnon [50; 48; 51].

(** Theorem `id_prop : forall (P : Prop), P -> P := fun (P : Prop) (h : P) => h` *)
Definition idPropType : Expr :=
  EForall (ESort LZero) (EForall (EBVar 0) (EBVar 1)).

Definition idPropProof : Expr :=
  ELam (ESort LZero) (ELam (EBVar 0) (EBVar 0)).

Definition validDeclStream : list Declaration :=
  builtinPreludeDecls ++
  [ DeclInd
      [ CIInd (mkConstantVal unitIndName [] (ESort (LSucc LZero)))
          (mkIndCaps false NAnon 0 0 false 0 false);
        CIRec (mkConstantVal unitRecName [] (EForall (EConst unitIndName []) (EConst unitIndName [])))
          0 0 [mkRecRule unitCtorName 0 0 FirePlain (ELam (EConst unitIndName []) (EBVar 0)) false false] ] 0;
    DeclThm (mkConstantVal idPropName [] idPropType) idPropProof ].

Definition defaultPins : NatOpPinSet :=
  mkNatOpPinSet 0 (ESort LZero) (ESort LZero).

(** Verify by direct computation that `checkDecls ModeVerified` accepts `validDeclStream` *)
Example test_validDeclStream_accepted :
  exists env, checkDecls ModeVerified defaultPins validDeclStream = inr env.
Proof.
  eexists. vm_compute. reflexivity.
Qed.

(** Combine computational acceptance with `model_exists` to prove `validDeclStream` has a set-theoretic `Model` *)
Theorem test_validDeclStream_has_model {V : Type}
    (C : CoreBridge.P.Ops V) (M : CoreBridge.P.Meta V) (H : CoreBridge.P.Laws C) :
  exists env,
    checkDecls ModeVerified defaultPins validDeclStream = inr env /\
    inhabited (@Model V (CoreBridge.fromCore C M H) env).
Proof.
  destruct test_validDeclStream_accepted as [env Hchk].
  exists env. split; [exact Hchk |].
  exact (model_exists C M H defaultPins validDeclStream env Hchk).
Qed.

(** ** 6. End-to-End `False` Theorem Rejection Tests (Concrete & Universal) *)

(** A concrete 4-line multi-digit `lean4export` byte stream declaring a theorem of `False`
    with multi-digit table indices `i = 12, j = 34, k = 56, v = 34, nameId = 90` *)
Definition sampleFalseExportChunks (v : nat) : list (list nat) :=
  [ line_nameFalse 12 ++ 10 ::
      line_constFalse 34 12 ++ 10 ::
        line_nameThm 56 90 ++ 10 ::
          line_thm 56 34 v ++ [10] ].

(** Proof 1 (Direct Execution): For a concrete bogus proof index (`v = 34`), `runPipeline`
    computes `inl (ErrTypeMismatch (NStr NAnon [57; 48]))` *)
Example test_sampleFalseExport_rejected_compute :
  runPipeline (sampleFalseExportChunks 34) = inl (ErrTypeMismatch (NStr NAnon [57; 48])).
Proof. vm_compute. reflexivity. Qed.

(** Proof 2 (Universal Consistency Guarantee): For ANY proof index `v : nat`,
    `sampleFalseExportChunks v` matches `jsonWithTheoremFalse`, so under `SetTheory`
    it is guaranteed to be rejected with `inl e` by `no_False_declaration`. *)
Theorem test_sampleFalseExport_rejected_for_all_proofs {V : Type}
    (C : CoreBridge.P.Ops V) (M : CoreBridge.P.Meta V) (H : CoreBridge.P.Laws C) (v : nat) :
  exists e, runPipeline (sampleFalseExportChunks v) = inl e.
Proof.
  apply (@no_False_declaration V C M H).
  unfold jsonWithTheoremFalse, sampleFalseExportChunks.
  exists [], [], [], [], [], 12, 34, 56, v, 90.
  repeat split; try exact I.
  simpl. rewrite app_nil_r. reflexivity.
Qed.

Print Assumptions test_validDeclStream_has_model.
Print Assumptions test_sampleFalseExport_rejected_for_all_proofs.

(** Names are byte components: the former False/1 alias and leading-zero
    collapse are rejected by concrete computations in the live scanner. *)
Example test_name_false_not_decimal : falseName <> NStr NAnon [49].
Proof. discriminate. Qed.
Example test_name_zero_prefix_distinct : NStr NAnon [48;49] <> NStr NAnon [49].
Proof. discriminate. Qed.
Example test_scanner_preserves_zero_prefix :
  scanLine (tpl_in ++ [49] ++ tpl_strPre0 ++ [48;49] ++ tpl_quoteClose) =
  inr (LRNameStr 1 0 [48;49]).
Proof. vm_compute; reflexivity. Qed.
Example test_numeric_component_distinct : NNum NAnon 1 <> NStr NAnon [49].
Proof. discriminate. Qed.
Example test_const_universe_indices :
  let st := mkStateD [(1,natName)] [(0,LZero);(2,LSucc LZero)] [] [] in
  applyLine st (LRExprConst 3 1 [2;0]) =
  inr (mkStateD [(1,natName)] [(0,LZero);(2,LSucc LZero)]
    [(3,EConst natName [LSucc LZero;LZero])] []).
Proof. vm_compute; reflexivity. Qed.
Example test_const_missing_universe_index :
  applyLine StateD_init (LRExprConst 1 0 [7]) = inl ErrParseError.
Proof. vm_compute; reflexivity. Qed.

(** The checker uses the full option-valued comparator's positive verdict. *)
Example checker_compares_commuted_universe_maxima :
  isDefEq 20 Env_empty []
    (ESort (LMax (LParam uParamName) (LParam vParamName)))
    (ESort (LMax (LParam vParamName) (LParam uParamName))) = true.
Proof. vm_compute; reflexivity. Qed.
Example checker_compares_distributed_imax :
  isDefEq 20 Env_empty []
    (ESort (LIMax (LParam uParamName) (LMax (LParam vParamName) (LParam natName))))
    (ESort (LMax (LIMax (LParam uParamName) (LParam vParamName))
      (LIMax (LParam uParamName) (LParam natName)))) = true.
Proof. vm_compute; reflexivity. Qed.

(** List parameter names belong to each declaration; they need not be u or
    even agree between List, List.nil and List.cons. *)
Definition alternate_string_env : Env :=
  mkEnv
    ([CIAxiom (mkConstantVal CoreLiterals.stringName [] (ESort (LSucc LZero)));
      CIAxiom (mkConstantVal stringOfListName []
        (EForall LiteralSound.charListTy (EConst CoreLiterals.stringName [])));
      CIAxiom (mkConstantVal listName [uParamName] (CoreLiterals.listTy uParamName));
      CIAxiom (mkConstantVal listNilName [vParamName] (CoreLiterals.listNilTy vParamName));
      CIAxiom (mkConstantVal listConsName [NAnon] (CoreLiterals.listConsTy NAnon));
      CIAxiom (mkConstantVal charName [] (ESort (LSucc LZero)));
      CIAxiom (mkConstantVal charOfNatName [] (EForall (EConst natName []) (EConst charName [])))]
      ++ env_consts (BasisSyntax.natInstalledEnv Env_empty))
    (env_tables Env_empty).
Example alternate_string_source_guard :
  CoreLiterals.strLitSupported alternate_string_env = true.
Proof. vm_compute; reflexivity. Qed.
Example alternate_string_legacy_guard : checkStrLitWf alternate_string_env = true.
Proof. vm_compute; reflexivity. Qed.
Example alternate_string_inference : forall s,
  Infer alternate_string_env [] (ELit (LitStr s)) (EConst CoreLiterals.stringName []).
Proof. intro s; apply LiteralSound.str_infer; exact alternate_string_source_guard. Qed.
