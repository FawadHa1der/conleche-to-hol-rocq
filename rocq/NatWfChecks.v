(** Exact source WF Nat pin variants, statements and checking stages.
    Proof blobs remain input data. Error kinds and variant order are kept;
    diagnostic strings are normalized to NativeNatUnsupported. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SyntaxEquality Semantics BasisSyntax
  BlockInstall CoreLiterals CoreNative NatOperationChecks.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfChecks.
Import BlockInstallation CoreLiterals CoreNative NatOperationChecks.
Record PinSet := mkPinSet {
  toolchain : list nat;
  divPin : Expr;
  modPin : Expr;
  gcdPin : Expr;
  landPin : Expr;
  lorPin : Expr;
  xorPin : Expr;
  shiftLeftPin : Expr;
  shiftRightPin : Expr;
  divProofs : list Expr;
  modProofs : list Expr;
  gcdProofs : list Expr;
  landProofs : list Expr;
  lorProofs : list Expr;
  xorProofs : list Expr;
  shiftLeftProofs : list Expr;
  shiftRightProofs : list Expr;
  divTypePins : list (Name*Expr);
  modTypePins : list (Name*Expr);
  gcdTypePins : list (Name*Expr);
  landTypePins : list (Name*Expr);
  lorTypePins : list (Name*Expr);
  xorTypePins : list (Name*Expr);
  shiftLeftTypePins : list (Name*Expr);
  shiftRightTypePins : list (Name*Expr)
}.
Definition divModDeclPin (ps : PinSet) c : Expr :=
  if Name_eqb c natDivName then divPin ps else
  if Name_eqb c natGcdName then gcdPin ps else
  if Name_eqb c natLandName then landPin ps else
  if Name_eqb c natLorName then lorPin ps else
  if Name_eqb c natXorName then xorPin ps else
  if Name_eqb c natShiftLeftName then shiftLeftPin ps else
  if Name_eqb c natShiftRightName then shiftRightPin ps else
  modPin ps.
Definition divModCertProofs (ps : PinSet) c : list Expr :=
  if Name_eqb c natDivName then divProofs ps else
  if Name_eqb c natGcdName then gcdProofs ps else
  if Name_eqb c natLandName then landProofs ps else
  if Name_eqb c natLorName then lorProofs ps else
  if Name_eqb c natXorName then xorProofs ps else
  if Name_eqb c natShiftLeftName then shiftLeftProofs ps else
  if Name_eqb c natShiftRightName then shiftRightProofs ps else
  modProofs ps.
Definition divModTypePins (ps : PinSet) c : list (Name*Expr) :=
  if Name_eqb c natDivName then divTypePins ps else
  if Name_eqb c natGcdName then gcdTypePins ps else
  if Name_eqb c natLandName then landTypePins ps else
  if Name_eqb c natLorName then lorTypePins ps else
  if Name_eqb c natXorName then xorTypePins ps else
  if Name_eqb c natShiftLeftName then shiftLeftTypePins ps else
  if Name_eqb c natShiftRightName then shiftRightTypePins ps else
  modTypePins ps.
Definition typePinStored env n := match Env_find env n with
  | Some ci=>cv_type (toConstantVal ci) | None=>ESort LZero end.
Definition divModCertStmts c : list (list Expr*Expr) :=
  let natTy:=EConst natName [] in let x:=EFVar 0 natTy in let y:=EFVar 1 natTy in
  let one:=app1 natSuccName (EConst natZeroName []) in
  let ble2:=app2 natBleName in
  let eqB:=fun a b=>EApp (EApp (EApp (EConst eqName [LSucc LZero]) (EConst boolName [])) a) b in
  let eqN:=fun a b=>EApp (EApp (EApp (EConst eqName [LSucc LZero]) natTy) a) b in
  let op2:=app2 c in let sub2:=app2 natSubName in
  let bT:=EConst boolTrueName [] in let bF:=EConst boolFalseName [] in
  let z:=EConst natZeroName [] in let two:=app1 natSuccName one in
  let mod2:=app2 natModName in let div2:=app2 natDivName in
  let add2:=app2 natAddName in let mul2:=app2 natMulName in
  if Name_eqb c natGcdName then
    [([eqB (ble2 one x) bT],eqN (op2 x y) (op2 (mod2 y x) x));
     ([eqB (ble2 one x) bF],eqN (op2 x y) y)] else
  if Name_eqb c natShiftLeftName then
    [([eqB (ble2 one y) bT],eqN (op2 x y) (op2 (mul2 two x) (sub2 y one)));
     ([eqB (ble2 one y) bF],eqN (op2 x y) x)] else
  if Name_eqb c natShiftRightName then
    [([eqB (ble2 one y) bT],eqN (op2 x y) (div2 (op2 x (sub2 y one)) two));
     ([eqB (ble2 one y) bF],eqN (op2 x y) x)] else
  if Name_eqb c natLandName then
    [([eqB (ble2 one x) bT],eqN (op2 x y)
      (add2 (mul2 two (op2 (div2 x two) (div2 y two))) (mul2 (mod2 x two) (mod2 y two))));
     ([eqB (ble2 one x) bF],eqN (op2 x y) z)] else
  if Name_eqb c natLorName then
    [([eqB (ble2 one x) bT],eqN (op2 x y)
      (add2 (mul2 two (op2 (div2 x two) (div2 y two)))
        (sub2 (add2 (mod2 x two) (mod2 y two)) (mul2 (mod2 x two) (mod2 y two)))));
     ([eqB (ble2 one x) bF],eqN (op2 x y) y)] else
  if Name_eqb c natXorName then
    [([eqB (ble2 one x) bT],eqN (op2 x y)
      (add2 (mul2 two (op2 (div2 x two) (div2 y two))) (mod2 (add2 (mod2 x two) (mod2 y two)) two)));
     ([eqB (ble2 one x) bF],eqN (op2 x y) y)] else
  let recRhs:=if Name_eqb c natDivName then app1 natSuccName (op2 (sub2 x y) y) else op2 (sub2 x y) y in
  let baseRhs:=if Name_eqb c natDivName then z else x in
    [([eqB (ble2 y x) bT;eqB (ble2 one y) bT],eqN (op2 x y) recRhs);
     ([eqB (ble2 y x) bF],eqN (op2 x y) baseRhs);
     ([eqB (ble2 one y) bF],eqN (op2 x y) baseRhs)].
Definition divModCertApplied proof hyps :=
  let base:=EApp (EApp proof (EFVar 0 (EConst natName []))) (EFVar 1 (EConst natName [])) in
  match hyps with
  | [h1]=>EApp base (EFVar 2 h1)
  | [h1;h2]=>EApp (EApp base (EFVar 2 h1)) (EFVar 3 h2)
  | _=>base end.
Definition divModCertGuard env c annVal hyps eqE proof :=
  let proof':=substConstAll c annVal proof in
  looseBVarsBounded 0 proof' && negb (hasFvar proof') && allLevelParamsDefined [] proof' && constsResolve env proof' &&
  forallb (fun h=>constsResolve env h) (map (substConst0 c annVal) hyps) &&
  constsResolve env (substConst0 c annVal eqE).
Fixpoint checkDivModCerts ops env c annVal stmts proofs : Result bool := match stmts,proofs with
  | [],[]=>ret true
  | (hyps,eqE)::srest,proof::prest=>
    if divModCertGuard env c annVal hyps eqE proof then
      let applied:=divModCertApplied (substConstAll c annVal proof) (map (substConst0 c annVal) hyps) in
      tp<-opInfer ops env 4 applied;;
      ok<-opDefEq ops env 4 tp (substConst0 c annVal eqE);;
      if ok then checkDivModCerts ops env c annVal srest prest else ret false
    else ret false
  | _,_=>ret false end.
Definition divModEnvGuard env c :=
  natOpGuard env c && forallb (natOpStoredOk env) (natOpDeps c) &&
  (match Env_find env eqName with Some ci=>ci_eqb ci BasisSyntax.eqRaw|None=>false end) &&
  (match Env_find env boolTrueName with Some ci=>eqExpr (cv_type (toConstantVal ci)) (EConst boolName [])|None=>false end) &&
  (match Env_find env boolFalseName with Some ci=>eqExpr (cv_type (toConstantVal ci)) (EConst boolName [])|None=>false end).
Definition divModPinGuard ps env c :=
  looseBVarsBounded 0 (divModDeclPin ps c) && negb (hasFvar (divModDeclPin ps c)) &&
  allLevelParamsDefined [] (divModDeclPin ps c) && constsResolve env (divModDeclPin ps c) &&
  forallb (fun p=>isSome (Env_find env (fst p)) && negb (hasFvar (typePinStored env (fst p))) &&
    looseBVarsBounded 0 (snd p) && negb (hasFvar (snd p)) && constsResolve env (snd p)) (divModTypePins ps c).
Definition divModCertsGuard ps env c annVal :=
  forallb (fun p=>divModCertGuard env c annVal (fst (fst p)) (snd (fst p)) (snd p))
    (combine (divModCertStmts c) (divModCertProofs ps c)).
Fixpoint checkTypePins ops env pins : Result bool := match pins with
  | []=>ret true | (n,ty)::rest=>ok<-opDefEq ops env 0 (typePinStored env n) ty;;
      if ok then checkTypePins ops env rest else ret false end.
Definition checkDivModPinAt ops env c value ps : Result bool :=
  okTypes<-checkTypePins ops env (divModTypePins ps c);;
  if okTypes then
    okPin<-opDefEq ops env 0 value (divModDeclPin ps c);;
    if okPin then checkDivModCerts ops env c value (divModCertStmts c) (divModCertProofs ps c)
    else ret false
  else ret false.
Fixpoint checkDivModPinLoop ops env c value pins : Result unit := match pins with
  | []=>fail Unsupported NativeNatUnsupported
  | ps::rest=>if divModPinGuard ps env c && divModCertsGuard ps env c value then
      ok<-checkDivModPinAt ops env c value ps;;
      if ok then ret tt else checkDivModPinLoop ops env c value rest
    else checkDivModPinLoop ops env c value rest end.
Definition checkDivModPin ops pins env env2 c : Result unit :=
  if divModEnvGuard env2 c then
    match Env_find env2 c with
    | Some (CIDefn _ value _)=>checkDivModPinLoop ops env c value pins
    | _=>fail Internal NativeNatUnsupported end
  else fail Unsupported NativeNatUnsupported.
End NatWfChecks.
