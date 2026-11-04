(* Exact hand-pinned WF characteristic statements and hypothesis application. *)
open Con_leche;;
open Source_syntax;;
open Source_native;;
open Source_nat_equations;;
let SOURCE_NAT_EQ = new_definition
 `source_natEq ty a b=EApp(EApp(EApp(EConst eqName[LSucc LZero])ty)a)b`;;
let SOURCE_WF_STATEMENTS = new_definition
 `source_divModCertStmts c =
  let natTy=EConst natName [] in let x=EFVar 0 natTy in let y=EFVar 1 natTy in
  let z=EConst natZeroName [] in let one=source_natAp1 natSuccName z in
  let two=source_natAp1 natSuccName one in
  let ble2=source_natAp2 source_natBleName in
  let eqB=source_natEq(EConst source_boolName []) in let eqN=source_natEq natTy in
  let op2=source_natAp2 c in let sub2=source_natAp2 source_natSubName in
  let bT=EConst source_boolTrueName [] in let bF=EConst source_boolFalseName [] in
  let mod2=source_natAp2 natModName in let div2=source_natAp2 natDivName in
  let add2=source_natAp2 source_natAddName in let mul2=source_natAp2 source_natMulName in
  if c=source_natGcdName then
   [([eqB(ble2 one x)bT],eqN(op2 x y)(op2(mod2 y x)x));([eqB(ble2 one x)bF],eqN(op2 x y)y)] else
  if c=source_natShiftLeftName then
   [([eqB(ble2 one y)bT],eqN(op2 x y)(op2(mul2 two x)(sub2 y one)));([eqB(ble2 one y)bF],eqN(op2 x y)x)] else
  if c=source_natShiftRightName then
   [([eqB(ble2 one y)bT],eqN(op2 x y)(div2(op2 x(sub2 y one))two));([eqB(ble2 one y)bF],eqN(op2 x y)x)] else
  if c=source_natLandName then
   [([eqB(ble2 one x)bT],eqN(op2 x y)(add2(mul2 two(op2(div2 x two)(div2 y two)))(mul2(mod2 x two)(mod2 y two))));
    ([eqB(ble2 one x)bF],eqN(op2 x y)z)] else
  if c=source_natLorName then
   [([eqB(ble2 one x)bT],eqN(op2 x y)(add2(mul2 two(op2(div2 x two)(div2 y two)))
     (sub2(add2(mod2 x two)(mod2 y two))(mul2(mod2 x two)(mod2 y two)))));
    ([eqB(ble2 one x)bF],eqN(op2 x y)y)] else
  if c=source_natXorName then
   [([eqB(ble2 one x)bT],eqN(op2 x y)(add2(mul2 two(op2(div2 x two)(div2 y two)))(mod2(add2(mod2 x two)(mod2 y two))two)));
    ([eqB(ble2 one x)bF],eqN(op2 x y)y)] else
  let recRhs=if c=natDivName then source_natAp1 natSuccName(op2(sub2 x y)y) else op2(sub2 x y)y in
  let baseRhs=if c=natDivName then z else x in
  [([eqB(ble2 y x)bT;eqB(ble2 one y)bT],eqN(op2 x y)recRhs);
   ([eqB(ble2 y x)bF],eqN(op2 x y)baseRhs);([eqB(ble2 one y)bF],eqN(op2 x y)baseRhs)]`;;
let SOURCE_WF_APPLIED = new_definition
 `source_divModCertApplied proof hyps=
  let base=EApp(EApp proof(EFVar 0(EConst natName [])))(EFVar 1(EConst natName [])) in
  match hyps with [h1] -> EApp base(EFVar 2 h1) |
    [h1;h2] -> EApp(EApp base(EFVar 2 h1))(EFVar 3 h2) | _ -> base`;;
let SOURCE_WF_APPLIED_ONE = prove
 (`!proof h. source_divModCertApplied proof[h]=
   EApp(EApp(EApp proof(EFVar 0(EConst natName [])))(EFVar 1(EConst natName [])))(EFVar 2 h)`,
  REWRITE_TAC[SOURCE_WF_APPLIED; LET_DEF; LET_END_DEF]);;
let SOURCE_WF_APPLIED_TWO = prove
 (`!proof h1 h2. source_divModCertApplied proof[h1;h2]=
   EApp(EApp(EApp(EApp proof(EFVar 0(EConst natName [])))(EFVar 1(EConst natName [])))(EFVar 2 h1))(EFVar 3 h2)`,
  REWRITE_TAC[SOURCE_WF_APPLIED; LET_DEF; LET_END_DEF]);;
let SOURCE_WF_STATEMENT_COUNT = prove
 (`!c. MEM c source_natWfNames ==> LENGTH(source_divModCertStmts c)=if c=natDivName \/ c=natModName then 3 else 2`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_NAT_WF_NAMES; MEM] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC(SOURCE_WF_STATEMENTS::LET_DEF::LET_END_DEF::LENGTH::source_native_name_rewrites) THEN CONV_TAC NUM_REDUCE_CONV);;
let SOURCE_WF_HYPOTHESIS_COUNTS = prove
 (`!c. ALL(\st. LENGTH(FST st)=1 \/ LENGTH(FST st)=2)(source_divModCertStmts c)`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_WF_STATEMENTS; LET_DEF; LET_END_DEF] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN REWRITE_TAC[ALL; FST; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
let source_nat_wf_statements_theorems = [
 "SOURCE_WF_APPLIED_ONE",SOURCE_WF_APPLIED_ONE;
 "SOURCE_WF_APPLIED_TWO",SOURCE_WF_APPLIED_TWO;
 "SOURCE_WF_STATEMENT_COUNT",SOURCE_WF_STATEMENT_COUNT;
 "SOURCE_WF_HYPOTHESIS_COUNTS",SOURCE_WF_HYPOTHESIS_COUNTS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF STATEMENTS VERIFIED] %s\n%!" name) source_nat_wf_statements_theorems;;
