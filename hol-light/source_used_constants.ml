(* Exact shared-node-aware dependency traversal from Frontend/NatOpGround. *)
open Con_leche;;
open Source_native;;
open Source_nat_pins;;
let SOURCE_USED_GO = new_recursive_definition expr_RECURSION
 `(!seen acc i. source_usedGo seen acc(EBVar i)=if MEM (EBVar i) seen then (seen,acc) else (CONS(EBVar i)seen,acc)) /\
  (!seen acc i ty. source_usedGo seen acc(EFVar i ty)=if MEM (EFVar i ty) seen then (seen,acc) else source_usedGo(CONS(EFVar i ty)seen)acc ty) /\
  (!seen acc u. source_usedGo seen acc(ESort u)=if MEM (ESort u) seen then (seen,acc) else (CONS(ESort u)seen,acc)) /\
  (!seen acc n us. source_usedGo seen acc(EConst n us)=if MEM (EConst n us) seen then (seen,acc) else (CONS(EConst n us)seen,APPEND acc[n])) /\
  (!seen acc a b. source_usedGo seen acc(EApp a b)=if MEM (EApp a b) seen then (seen,acc) else let st=source_usedGo(CONS(EApp a b)seen)acc a in source_usedGo(FST st)(SND st)b) /\
  (!seen acc a b. source_usedGo seen acc(ELam a b)=if MEM (ELam a b) seen then (seen,acc) else let st=source_usedGo(CONS(ELam a b)seen)acc a in source_usedGo(FST st)(SND st)b) /\
  (!seen acc a b. source_usedGo seen acc(EForall a b)=if MEM (EForall a b) seen then (seen,acc) else let st=source_usedGo(CONS(EForall a b)seen)acc a in source_usedGo(FST st)(SND st)b) /\
  (!seen acc a b c. source_usedGo seen acc(ELet a b c)=if MEM (ELet a b c) seen then (seen,acc) else let st=source_usedGo(CONS(ELet a b c)seen)acc a in let st1=source_usedGo(FST st)(SND st)b in source_usedGo(FST st1)(SND st1)c) /\
  (!seen acc l. source_usedGo seen acc(ELit l)=if MEM (ELit l) seen then (seen,acc) else (CONS(ELit l)seen,acc)) /\
  (!seen acc n i e. source_usedGo seen acc(EProj n i e)=if MEM (EProj n i e) seen then (seen,acc) else source_usedGo(CONS(EProj n i e)seen)(APPEND acc[n])e)`;;
let SOURCE_USED_VISIT = new_definition
 `source_usedVisit st e=source_usedGo(FST st)(SND st)e`;;
let SOURCE_USED_RULES = new_recursive_definition list_RECURSION
 `(!st. source_usedRules [] st=st) /\
  (!r rs st. source_usedRules(CONS r rs)st=source_usedRules rs(source_usedVisit st(rr_rhs r)))`;;
let SOURCE_USED_INFO = new_definition
 `source_usedInfo st ci=let next=source_usedVisit st(cv_type(toConstantVal ci)) in
  match ci with CIRec cv mi rp rules -> source_usedRules rules next | _ -> next`;;
let SOURCE_USED_INFOS = new_recursive_definition list_RECURSION
 `(!st. source_usedInfos [] st=st) /\
  (!ci rest st. source_usedInfos(CONS ci rest)st=source_usedInfos rest(source_usedInfo st ci))`;;
let SOURCE_USED_CONSTS = new_recursive_definition declaration_RECURSION
 `(!cv. source_usedConsts(DeclAxiom cv)=SND(source_usedGo [] [](cv_type cv))) /\
  (!cv value hint. source_usedConsts(DeclDefn cv value hint)=SND(source_usedVisit(source_usedGo [] [](cv_type cv))value)) /\
  (!cv value. source_usedConsts(DeclThm cv value)=SND(source_usedVisit(source_usedGo [] [](cv_type cv))value)) /\
  (!cv value. source_usedConsts(DeclOpaque cv value)=SND(source_usedVisit(source_usedGo [] [](cv_type cv))value)) /\
  (!kind. source_usedConsts(DeclBasis kind)=[]) /\
  (!block np. source_usedConsts(DeclInd block np)=SND(source_usedInfos block([],[]))) /\
  (!kind cv. source_usedConsts(DeclQuot kind cv)=[])`;;
let SOURCE_IS_NAT_OP_RECORD = new_recursive_definition declaration_RECURSION
 `(!cv. source_isNatOpRecord(DeclAxiom cv)=NONE) /\
  (!cv value hint. source_isNatOpRecord(DeclDefn cv value hint)=if MEM(cv_name cv)source_natWfNames \/ MEM(cv_name cv)source_natOpNames then SOME(cv_name cv) else NONE) /\
  (!cv value. source_isNatOpRecord(DeclThm cv value)=NONE) /\
  (!cv value. source_isNatOpRecord(DeclOpaque cv value)=NONE) /\
  (!kind. source_isNatOpRecord(DeclBasis kind)=NONE) /\
  (!block np. source_isNatOpRecord(DeclInd block np)=NONE) /\
  (!kind cv. source_isNatOpRecord(DeclQuot kind cv)=NONE)`;;
let SOURCE_ACC_EXT = new_definition `source_accExt (a:A list)b <=> ?extra. b=APPEND a extra`;;
let SOURCE_ACC_REFL = prove
 (`!a:A list. source_accExt a a`,REWRITE_TAC[SOURCE_ACC_EXT] THEN MESON_TAC[APPEND_NIL]);;
let SOURCE_ACC_APPEND = prove
 (`!a b:A list. source_accExt a(APPEND a b)`,REWRITE_TAC[SOURCE_ACC_EXT] THEN MESON_TAC[]);;
let SOURCE_ACC_TRANS = prove
 (`!a b c:A list. source_accExt a b /\ source_accExt b c ==> source_accExt a c`,
  REWRITE_TAC[SOURCE_ACC_EXT] THEN MESON_TAC[APPEND_ASSOC]);;
let SOURCE_USED_HIT = prove
 (`!e seen acc. MEM e seen ==> source_usedGo seen acc e=(seen,acc)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_USED_GO] THEN SIMP_TAC[]);;
let SOURCE_USED_ACC = prove
 (`!e seen acc. source_accExt acc(SND(source_usedGo seen acc e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[SOURCE_USED_GO;LET_DEF;LET_END_DEF] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SND;SOURCE_ACC_REFL;SOURCE_ACC_APPEND] THEN
  ASM_MESON_TAC[SOURCE_ACC_TRANS;SOURCE_ACC_APPEND]);;
let SOURCE_USED_SHARED_ONCE = prove
 (`!n us name lps hint. source_usedConsts(DeclDefn(MK_constant_val name lps(EConst n us))(EConst n us)hint)=[n]`,
  REWRITE_TAC[SOURCE_USED_CONSTS;cv_type;SOURCE_USED_GO;SOURCE_USED_VISIT;MEM;FST;SND;APPEND]);;
let source_used_constants_theorems = [
 "SOURCE_ACC_REFL",SOURCE_ACC_REFL;
 "SOURCE_ACC_APPEND",SOURCE_ACC_APPEND;
 "SOURCE_ACC_TRANS",SOURCE_ACC_TRANS;
 "SOURCE_USED_HIT",SOURCE_USED_HIT;
 "SOURCE_USED_ACC",SOURCE_USED_ACC;
 "SOURCE_USED_SHARED_ONCE",SOURCE_USED_SHARED_ONCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE USED CONSTANTS VERIFIED] %s\n%!" name)source_used_constants_theorems;;
