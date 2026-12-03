(* The full-inference literal guards quantify over every knot fuel. *)
open Con_leche;;
open Source_resolution_ctor_checks;;
open Source_knot;;
open Source_declaration_checks;;
open Source_literal_checked;;
open Source_literal_prior;;
open Source_literal_formers;;
let SOURCE_FUELED_CHECKED_LITERAL_GUARDS = prove
 (`!mode fuel env cv. source_checkConstantVal(source_pureKnot mode fuel)env cv=INR T ==>
   source_termLiterals(source_literalGuard env)(cv_type cv)`,
  REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN] THEN MESON_TAC[SOURCE_KNOT_LITERAL_GUARDS]);;
let SOURCE_FUELED_FORMER_LITERAL_PRIOR = prove
 (`!mode fuel r env p isRec out cvs p1 cv. source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkConstantVal(source_pureKnot mode fuel)out cv=INR T ==> source_literalsResolved env(cv_type cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TERM_LITERALS_RAW THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_TERM_LITERALS_MONO THEN EXISTS_TAC `source_literalGuard out` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FUELED_CHECKED_LITERAL_GUARDS];ALL_TAC] THEN
  X_GEN_TAC `lit:kliteral` THEN BETA_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_FORMER_LITERAL_GUARD_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_FUELED_CTOR_LITERALS_PRIOR = prove
 (`!mode fuel r env p isRec out cvs p1 env0 members css sorts. source_storedResolved env env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkBlockCtors(source_pureKnot mode fuel)env0 out p1 members=INR(css,sorts) ==>
   !cs c. MEM cs css /\ MEM c cs ==> ALL(source_literalsResolved env)(FST(source_piBinders(cv_type(FST c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`members:(source_member_shape#constant_val)list`;`source_pureKnot mode fuel`;`env0:kenv`;`out:kenv`;`p1:source_block_shape`;`(css,sorts):((constant_val#num)list)list#((klevel list)list)list`]SOURCE_BLOCK_CTORS_VALIDATED) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM ALL_MEM]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_LITERALS_PI_DOMAINS THEN
  MATCH_MP_TAC SOURCE_FUELED_FORMER_LITERAL_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`fuel:num`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_MESON_TAC[]);;
let source_fueled_literal_support_theorems=[
 "SOURCE_FUELED_CHECKED_LITERAL_GUARDS",SOURCE_FUELED_CHECKED_LITERAL_GUARDS;
 "SOURCE_FUELED_FORMER_LITERAL_PRIOR",SOURCE_FUELED_FORMER_LITERAL_PRIOR;
 "SOURCE_FUELED_CTOR_LITERALS_PRIOR",SOURCE_FUELED_CTOR_LITERALS_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED LITERAL SUPPORT VERIFIED] %s\n%!" name)source_fueled_literal_support_theorems;;
