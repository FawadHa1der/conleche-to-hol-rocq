(* Exact WF certificate and pin-variant stages from Checker.lean.
   Attempts run in the pre-insertion environment. A thrown error propagates;
   only a boolean mismatch continues to the next variant. *)
open Con_leche;;
open Source_syntax;;
open Source_constants;;
open Source_inference;;
open Source_native;;
open Source_nat_pins;;
open Source_nat_equations;;
open Source_nat_wf_pins;;
open Source_nat_wf_statements;;
let SOURCE_SUBST_CONST_ALL = new_recursive_definition expr_RECURSION
 `(!n r i. source_substConstAll n r(EBVar i)=EBVar i) /\
  (!n r i ty. source_substConstAll n r(EFVar i ty)=EFVar i ty) /\
  (!n r u. source_substConstAll n r(ESort u)=ESort u) /\
  (!n r c us. source_substConstAll n r(EConst c us)=if c=n /\ us=[] then r else EConst c us) /\
  (!n r f a. source_substConstAll n r(EApp f a)=EApp(source_substConstAll n r f)(source_substConstAll n r a)) /\
  (!n r A b. source_substConstAll n r(ELam A b)=ELam(source_substConstAll n r A)(source_substConstAll n r b)) /\
  (!n r A b. source_substConstAll n r(EForall A b)=EForall(source_substConstAll n r A)(source_substConstAll n r b)) /\
  (!n r A v b. source_substConstAll n r(ELet A v b)=ELet(source_substConstAll n r A)(source_substConstAll n r v)(source_substConstAll n r b)) /\
  (!n r l. source_substConstAll n r(ELit l)=ELit l) /\
  (!n r s i e. source_substConstAll n r(EProj s i e)=EProj s i(source_substConstAll n r e))`;;
let SOURCE_WF_ZIP = new_recursive_definition list_RECURSION
 `(!ys:B list. source_wfZip ([]:A list)ys=[]) /\
  (!x xs ys. source_wfZip(CONS x xs)ys=match ys with [] -> [] | CONS y rest -> CONS(x,y)(source_wfZip xs rest))`;;
let SOURCE_WF_CERT_GUARD = new_definition
 `source_divModCertGuard env c value hyps eqE proof <=>
  let p=source_substConstAll c value proof in
  source_bvarBound p=0 /\ ~source_hasFvar p /\ source_exprParams [] p /\ source_constsResolve env p /\
  ALL(source_constsResolve env)(MAP(source_substConst0 c value)hyps) /\ source_constsResolve env(source_substConst0 c value eqE)`;;
let SOURCE_WF_CHECK_CERTS = new_recursive_definition list_RECURSION
 `(!r env c value proofs. source_checkDivModCerts r env c value [] proofs=INR(proofs=[])) /\
  (!r env c value st rest proofs. source_checkDivModCerts r env c value(CONS st rest)proofs=
   match proofs with [] -> INR F | CONS proof prest ->
    if source_divModCertGuard env c value(FST st)(SND st)proof then
     source_bind(source_call_infer r env 4(source_divModCertApplied(source_substConstAll c value proof)(MAP(source_substConst0 c value)(FST st))))(\ty.
     source_bind(source_call_defeq r env 4 ty(source_substConst0 c value(SND st)))(\ok.
      if ok then source_checkDivModCerts r env c value rest prest else INR F)) else INR F)`;;
let SOURCE_WF_ENV_GUARD = new_definition
 `source_divModEnvGuard env c <=> source_natOpGuard env c /\ ALL(source_natOpStoredOk env)(source_natOpDeps c) /\
  Env_find env eqName=SOME eqCI /\
  source_optGuard(\ci. cv_type(toConstantVal ci)=EConst source_boolName [])(Env_find env source_boolTrueName) /\
  source_optGuard(\ci. cv_type(toConstantVal ci)=EConst source_boolName [])(Env_find env source_boolFalseName)`;;
let SOURCE_WF_PIN_GUARD = new_definition
 `source_divModPinGuard ps env c <=> source_bvarBound(source_divModDeclPin ps c)=0 /\
  ~source_hasFvar(source_divModDeclPin ps c) /\ source_exprParams [](source_divModDeclPin ps c) /\
  source_constsResolve env(source_divModDeclPin ps c) /\
  ALL(\p. ~(Env_find env(FST p)=NONE) /\ ~source_hasFvar(source_typePinStored env(FST p)) /\
    source_bvarBound(SND p)=0 /\ ~source_hasFvar(SND p) /\ source_constsResolve env(SND p))(source_divModTypePins ps c)`;;
let SOURCE_WF_CERTS_GUARD = new_definition
 `source_divModCertsGuard ps env c value <=> ALL(\p.
   source_divModCertGuard env c value(FST(FST p))(SND(FST p))(SND p))
    (source_wfZip(source_divModCertStmts c)(source_divModCertProofs ps c))`;;
let SOURCE_WF_CHECK_TYPES = new_recursive_definition list_RECURSION
 `(!r env. source_checkTypePins r env []=INR T) /\
  (!r env p rest. source_checkTypePins r env(CONS p rest)=
   source_bind(source_call_defeq r env 0(source_typePinStored env(FST p))(SND p))(\ok.
     if ok then source_checkTypePins r env rest else INR F))`;;
let SOURCE_WF_CHECK_AT = new_definition
 `source_checkDivModPinAt r env c value ps=
  source_bind(source_checkTypePins r env(source_divModTypePins ps c))(\okTypes. if okTypes then
   source_bind(source_call_defeq r env 0 value(source_divModDeclPin ps c))(\okPin. if okPin then
    source_checkDivModCerts r env c value(source_divModCertStmts c)(source_divModCertProofs ps c) else INR F) else INR F)`;;
let SOURCE_WF_CHECK_LOOP = new_recursive_definition list_RECURSION
 `(!r env c value. source_checkDivModPinLoop r env c value []=source_fail SourceUnsupported SourceNativeNatUnsupported) /\
  (!r env c value ps rest. source_checkDivModPinLoop r env c value(CONS ps rest)=
   if source_divModPinGuard ps env c /\ source_divModCertsGuard ps env c value then
    source_bind(source_checkDivModPinAt r env c value ps)(\ok. if ok then INR T else source_checkDivModPinLoop r env c value rest)
   else source_checkDivModPinLoop r env c value rest)`;;
let SOURCE_WF_CHECK_PIN = new_definition
 `source_checkDivModPin r pins env out c=if source_divModEnvGuard out c then
   match Env_find out c with SOME(CIDefn cv value hint) -> source_checkDivModPinLoop r env c value pins |
    _ -> source_fail SourceInternal SourceNativeNatUnsupported
  else source_fail SourceUnsupported SourceNativeNatUnsupported`;;
let SOURCE_WF_TYPES_RUN = prove
 (`!pins r env. source_checkTypePins r env pins=INR T <=>
   ALL(\p. source_call_defeq r env 0(source_typePinStored env(FST p))(SND p)=INR T)pins`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_WF_CHECK_TYPES; ALL; SOURCE_BIND_SUCCESS; EXISTS_BOOL_THM; injectivity "sum"]);;
let SOURCE_WF_TYPES_FALSE = prove
 (`!r env p rest. source_call_defeq r env 0(source_typePinStored env(FST p))(SND p)=INR F ==>
   source_checkTypePins r env(CONS p rest)=INR F`,
  SIMP_TAC[SOURCE_WF_CHECK_TYPES; SOURCE_BIND_INR]);;
let SOURCE_WF_TYPES_ERROR = prove
 (`!r env p rest err. source_call_defeq r env 0(source_typePinStored env(FST p))(SND p)=INL err ==>
   source_checkTypePins r env(CONS p rest)=INL err`,
  SIMP_TAC[SOURCE_WF_CHECK_TYPES; SOURCE_BIND_INL]);;
let SOURCE_WF_LOOP_ERROR = prove
 (`!r env c value ps rest err. source_divModPinGuard ps env c /\ source_divModCertsGuard ps env c value /\
   source_checkDivModPinAt r env c value ps=INL err ==>
   source_checkDivModPinLoop r env c value(CONS ps rest)=INL err`,
  SIMP_TAC[SOURCE_WF_CHECK_LOOP; SOURCE_BIND_INL]);;
let SOURCE_WF_LOOP_SKIP = prove
 (`!r env c value ps rest. ~(source_divModPinGuard ps env c /\ source_divModCertsGuard ps env c value) \/
   source_checkDivModPinAt r env c value ps=INR F ==>
   source_checkDivModPinLoop r env c value(CONS ps rest)=source_checkDivModPinLoop r env c value rest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WF_CHECK_LOOP] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_BIND_INR]);;
let SOURCE_WF_LOOP_ACCEPT = prove
 (`!r env c value ps rest. source_divModPinGuard ps env c /\ source_divModCertsGuard ps env c value /\
   source_checkDivModPinAt r env c value ps=INR T ==>
   source_checkDivModPinLoop r env c value(CONS ps rest)=INR T`,
  SIMP_TAC[SOURCE_WF_CHECK_LOOP; SOURCE_BIND_INR]);;
let source_nat_wf_checks_theorems = [
 "SOURCE_WF_TYPES_RUN",SOURCE_WF_TYPES_RUN;
 "SOURCE_WF_TYPES_FALSE",SOURCE_WF_TYPES_FALSE;
 "SOURCE_WF_TYPES_ERROR",SOURCE_WF_TYPES_ERROR;
 "SOURCE_WF_LOOP_ERROR",SOURCE_WF_LOOP_ERROR;
 "SOURCE_WF_LOOP_SKIP",SOURCE_WF_LOOP_SKIP;
 "SOURCE_WF_LOOP_ACCEPT",SOURCE_WF_LOOP_ACCEPT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF CHECKS VERIFIED] %s\n%!" name) source_nat_wf_checks_theorems;;
