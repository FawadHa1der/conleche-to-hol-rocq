(* Every former returned by checkBlockTele has passed the real constant
   validator, including the normalized telescope reconstruction branch. *)
open Con_leche;;
open Source_block_telescope;;
open Source_block_formers;;
open Source_declaration_checks;;
open Source_declaration_semantics;;
let SOURCE_SUM_TELE_CHECKED = prove
 (`!r env cv n cv0 out s. source_checkConstantVal r env cv0=INR T /\
   source_checkSumTele r env cv n cv0=INR(out,s) ==> source_checkConstantVal r env out=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_SUM_TELE] THEN
  STRUCT_CASES_TAC(ISPEC `source_stripPis n(cv_type cv0)`(cases "option")) THENL
   [REWRITE_TAC[SOURCE_BIND_SUCCESS;LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ;distinctness "kexpr";injectivity "kexpr"] THEN MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr list#kexpr`(cases "prod")) THEN
  STRUCT_CASES_TAC(ISPEC `y:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;LET_DEF;LET_END_DEF;injectivity "sum";PAIR_EQ;distinctness "kexpr";injectivity "kexpr"] THEN MESON_TAC[SOURCE_CHECK_CONSTANT_UNIT]);;
let SOURCE_BLOCK_FORMER_CHECKED = prove
 (`!r env np ms cv s. source_checkBlockTele r env np ms=INR(cv,s) ==>
   source_checkConstantVal r env cv=INR T`,
  REWRITE_TAC[SOURCE_BLOCK_TELE_RUN;FST;SND] THEN MESON_TAC[SOURCE_SUM_TELE_CHECKED]);;
let SOURCE_BLOCK_FORMER_SCOPE = prove
 (`!r env np ms cv s. source_checkBlockTele r env np ms=INR(cv,s) ==>
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0`,
  MESON_TAC[SOURCE_BLOCK_FORMER_CHECKED;SOURCE_CHECK_CONSTANT_SCOPE;SOURCE_CLOSED_WITH_PARAMS]);;
let SOURCE_BLOCK_FORMER_TYPE = prove
 (`!S cval env phi r np ms cv s rho. SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockTele r env np ms=INR(cv,s) ==>
   source_gradedTy S cval env phi rho(cv_type cv)`,
  MESON_TAC[SOURCE_BLOCK_FORMER_CHECKED;SOURCE_DECLARATION_TYPE]);;
let source_former_checked_theorems = [
 "SOURCE_BLOCK_FORMER_TYPE",SOURCE_BLOCK_FORMER_TYPE;
 "SOURCE_SUM_TELE_CHECKED",SOURCE_SUM_TELE_CHECKED;
 "SOURCE_BLOCK_FORMER_CHECKED",SOURCE_BLOCK_FORMER_CHECKED;
 "SOURCE_BLOCK_FORMER_SCOPE",SOURCE_BLOCK_FORMER_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER CHECKED VERIFIED] %s\n%!" name)source_former_checked_theorems;;
