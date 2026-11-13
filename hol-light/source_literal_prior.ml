(* Literal dependencies are derived from the existing full-inference guards.
   No new validation condition is added to the source checker. *)
open Con_leche;;
open Source_literal_formers;;
let SOURCE_FORMER_STRING_GUARD_PRIOR = prove
 (`!r env p isRec out cvs p1 cs. source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_strLitSupported out ==> source_constsResolve env(ELit(LitStr cs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_storedResolved env out` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_STORED_RESOLVED];ALL_TAC] THEN
  MP_TAC(SPEC `out:kenv` SOURCE_STR_GUARD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_resolved env stringOfListName` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_MONO_NONSORT_OLD THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`source_stringOfListType`] THEN
    ASM_REWRITE_TAC[SOURCE_STRING_OF_LIST_TYPE;SOURCE_PI_RESULT;distinctness "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `source_resolved env charOfNatName` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_MONO_NONSORT_OLD THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`source_charOfNatType`] THEN
    ASM_REWRITE_TAC[SOURCE_CHAR_OF_NAT_TYPE;SOURCE_PI_RESULT;distinctness "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `source_resolved env listNilName` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_POLY_NONSORT_OLD THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`source_listNilType`] THEN
    ASM_REWRITE_TAC[SOURCE_LIST_NIL_TYPE;SOURCE_PI_RESULT;distinctness "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `source_resolved env listConsName` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_POLY_NONSORT_OLD THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`source_listConsType`] THEN
    ASM_REWRITE_TAC[SOURCE_LIST_CONS_TYPE;SOURCE_PI_RESULT;distinctness "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve env source_stringOfListType` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_MONO_TYPE_RESOLVED];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve env(ELit(LitNat 0))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMER_NAT_GUARD_PRIOR];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_STRING_OF_LIST_TYPE;SOURCE_CONSTS_RESOLVE;SOURCE_LITERAL_NAMES;ALL]) THEN
  ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_LITERAL_NAMES;ALL]);;
let SOURCE_FORMER_LITERAL_GUARD_PRIOR = prove
 (`!lit r env p isRec out cvs p1. source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_literalGuard out lit ==> ALL(source_resolved env)(source_literalNames lit)`,
  MATCH_MP_TAC literal_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LITERAL_GUARD] THEN
  MESON_TAC[SOURCE_FORMER_NAT_GUARD_PRIOR;SOURCE_FORMER_STRING_GUARD_PRIOR;SOURCE_CONSTS_RESOLVE]);;
let SOURCE_CHECKED_FORMER_LITERAL_PRIOR = prove
 (`!mode r env p isRec out cvs p1 cv. source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkConstantVal(source_core mode)out cv=INR T ==> source_literalsResolved env(cv_type cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TERM_LITERALS_RAW THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_TERM_LITERALS_MONO THEN EXISTS_TAC `source_literalGuard out` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_CHECKED_CONSTANT_LITERAL_GUARDS];ALL_TAC] THEN
  X_GEN_TAC `lit:kliteral` THEN BETA_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_FORMER_LITERAL_GUARD_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_LITERALS_PI_DOMAINS = prove
 (`!e env. source_literalsResolved env e ==> ALL(source_literalsResolved env)(FST(source_piBinders e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_BINDERS;FST;ALL;SOURCE_LITERALS_RESOLVED] THEN MESON_TAC[]);;
let SOURCE_ACCEPTED_CTOR_LITERALS_PRIOR = prove
 (`!mode r env p isRec out cvs p1 env0 members css sorts. source_storedResolved env env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkBlockCtors(source_core mode)env0 out p1 members=INR(css,sorts) ==>
   !cs c. MEM cs css /\ MEM c cs ==> ALL(source_literalsResolved env)(FST(source_piBinders(cv_type(FST c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`members:(source_member_shape#constant_val)list`;`source_core mode`;`env0:kenv`;`out:kenv`;`p1:source_block_shape`;`(css,sorts):((constant_val#num)list)list#((klevel list)list)list`]SOURCE_BLOCK_CTORS_VALIDATED) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM ALL_MEM]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LITERALS_PI_DOMAINS THEN
  MATCH_MP_TAC SOURCE_CHECKED_FORMER_LITERAL_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_MESON_TAC[]);;
let source_literal_prior_theorems=[
 "SOURCE_FORMER_STRING_GUARD_PRIOR",SOURCE_FORMER_STRING_GUARD_PRIOR;
 "SOURCE_FORMER_LITERAL_GUARD_PRIOR",SOURCE_FORMER_LITERAL_GUARD_PRIOR;
 "SOURCE_CHECKED_FORMER_LITERAL_PRIOR",SOURCE_CHECKED_FORMER_LITERAL_PRIOR;
 "SOURCE_LITERALS_PI_DOMAINS",SOURCE_LITERALS_PI_DOMAINS;
 "SOURCE_ACCEPTED_CTOR_LITERALS_PRIOR",SOURCE_ACCEPTED_CTOR_LITERALS_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE LITERAL PRIOR VERIFIED] %s\n%!" name)source_literal_prior_theorems;;
