(** The complete syntax records of lean4export 3.x.
    Source: ConLeche/Frontend/Scan/Types.lean, pinned by UPSTREAM.lock.json.
    String payloads are decoded UTF-8 bytes, not name-table identifiers. *)
From Stdlib Require Import Lists.List Strings.String Strings.Ascii Arith.PeanoNat Bool.Bool.
Import ListNotations.
Set Implicit Arguments.
Module ScanTypes.
Definition Bytes := list nat.
Fixpoint bytes (s : string) : Bytes :=
  match s with EmptyString => [] | String c s' => nat_of_ascii c :: bytes s' end.
Inductive ErrTag :=
  | expectedObject
  | expectedKey
  | expectedColon
  | expectedComma
  | expectedList
  | unknownKey
  | duplicateKey
  | missingKey
  | mixedKeys
  | expectedNat
  | expectedString
  | expectedBool
  | badEscape
  | badUtf8
  | badBinderInfo
  | badHints
  | badNatVal
  | trailing
  | noProgress
.
Inductive NRes (A : Type) :=
  | ok (value : A) (rest : Bytes)
  | err (tag : ErrTag) (rest : Bytes).
Arguments ok {A} _ _.
Arguments err {A} _ _.
Definition resultRest {A} (r : NRes A) : Bytes := match r with ok _ r => r | err _ r => r end.
Definition resultMap {A B} (f : A -> B) (r : NRes A) : NRes B :=
  match r with ok x r => ok (f x) r | err e r => err e r end.
Inductive NameRec := NRStr (pre : nat) (s : Bytes) | NRNum (pre n : nat).
Inductive LevelRec := LRSucc (u : nat) | LRMax (u v : nat) | LRIMax (u v : nat) | LRParam (n : nat).
Inductive ExprRec :=
  | ERBvar (k : nat) | ERSort (u : nat) | ERConst (name : nat) (us : list nat)
  | ERApp (fn arg : nat) | ERLam (type body : nat) | ERForall (type body : nat)
  | ERLet (type value body : nat) | ERProj (typeName idx struct : nat)
  | ERNatVal (n : nat) | ERStrVal (s : Bytes).
Record CVRec := mkCVRec { cvName : nat; cvLevelParams : list nat; cvType : nat }.
Inductive HintsRec := HRAbbrev | HROpaque | HRRegular (n : nat).
Record RuleRec := mkRuleRec { ruleCtor : nat; ruleNfields : nat; ruleRhs : nat }.
Record IndTypeRec := mkIndTypeRec {
  typeCV : CVRec; typeCtors : list nat; typeIsRec : bool; typeIsReflexive : bool;
  typeIsUnsafe : bool; typeNumIndices : nat; typeNumNested : nat; typeNumParams : nat
}.
Record IndCtorRec := mkIndCtorRec {
  ctorCV : CVRec; ctorIsUnsafe : bool; ctorNumFields : nat; ctorNumParams : nat;
  ctorCidx : option nat; ctorInduct : option nat
}.
Record IndRecRec := mkIndRecRec {
  recCV : CVRec; recIsUnsafe : bool; recK : bool; recNumIndices : nat;
  recNumMinors : nat; recNumMotives : nat; recNumParams : nat; recRules : list RuleRec
}.
Inductive DeclRec :=
  | DRAx (cv : CVRec) (isUnsafe : bool)
  | DRDef (cv : CVRec) (value : nat) (hints : HintsRec) (safety : Bytes)
  | DRThm (cv : CVRec) (value : nat)
  | DROpaque (cv : CVRec) (value : nat) (isUnsafe : bool)
  | DRQuot (cv : CVRec) (kind : Bytes)
  | DRInd (types : list IndTypeRec) (ctors : list IndCtorRec) (recs : list IndRecRec).
Inductive LineRec :=
  | LRName (i : nat) (r : NameRec) | LRLevel (i : nat) (r : LevelRec)
  | LRExpr (i : nat) (r : ExprRec) | LRDecl (d : DeclRec) | LRHeader | LRBlank.
Inductive Key :=
  | kUnknown
  | kAll
  | kApp
  | kArg
  | kAxiom
  | kBinderInfo
  | kBody
  | kBvar
  | kCidx
  | kConst
  | kCtor
  | kCtors
  | kDef
  | kFn
  | kForallE
  | kHints
  | kI
  | kIdx
  | kIe
  | kIl
  | kImax
  | kIn
  | kInduct
  | kInductive
  | kIsRec
  | kIsReflexive
  | kIsUnsafe
  | kK
  | kKind
  | kLam
  | kLetE
  | kLevelParams
  | kMax
  | kMeta
  | kName
  | kNatVal
  | kNfields
  | kNondep
  | kNum
  | kNumFields
  | kNumIndices
  | kNumMinors
  | kNumMotives
  | kNumNested
  | kNumParams
  | kOpaque
  | kParam
  | kPre
  | kProj
  | kQuot
  | kRecs
  | kRegular
  | kRhs
  | kRules
  | kSafety
  | kSort
  | kStr
  | kStrVal
  | kStruct
  | kSucc
  | kThm
  | kType
  | kTypeName
  | kTypes
  | kUs
  | kValue
.
Inductive IdxKey := IdxIn | IdxIl | IdxIe.
Inductive LinePayload := LPAbsent | LPName (r : NameRec) | LPLevel (r : LevelRec)
  | LPExpr (r : ExprRec) | LPDecl (r : DeclRec) | LPHeader.
Definition isAbsent (p : LinePayload) := match p with LPAbsent => true | _ => false end.
End ScanTypes.
