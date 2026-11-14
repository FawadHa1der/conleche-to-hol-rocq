(* The original instantiated constructor signature and its exact selected
   normalized record both stay within the parameter prefix. *)
open Con_leche;;
open Source_class_former_range;;
open Source_class_signature_closure;;
open Source_motive_depth;;
let SOURCE_CLASS_CTOR_SIGNATURES_RANGE = prove
 (`!r env p tys rd ms c ca out n.
   source_fvarRange(cv_type(FST ca))=0 /\
   ALL(\e. source_fvarRange e<=n)(source_majorArgs(source_getDefault ms c source_defaultMajor)) /\
   ALL(\e. source_fvarRange(source_nfType e)<=n)(source_majorNfs(source_getDefault ms c source_defaultMajor)) /\
   source_classCtorOf r env p tys rd ms c ca=INR out ==>
   source_fvarRange(source_ctorDeclared out)<=n /\ source_fvarRange(source_ctorWalked out)<=n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[SOURCE_CTORDECLARED;SOURCE_CTORWALKED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_RANGE THEN MAP_EVERY EXISTS_TAC[
      `source_majorArgs(source_getDefault ms c source_defaultMajor)`;
      `source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST(ca:constant_val#num))`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_TARGET_CTOR_AT_RANGE;LE_0];
    MATCH_MP_TAC(BETA_RULE(ISPECL[
      `FILTER(\e. source_nfCtor e=cv_name(FST(ca:constant_val#num)))(source_majorNfs(source_getDefault ms c source_defaultMajor))`;
      `0`;`a:source_nest_ctor_nf`;`\e. source_fvarRange(source_nfType e)<=n`]SOURCE_NTH_OPTION_ALL)) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM;MEM_FILTER] THEN ASM_MESON_TAC[ALL_MEM]]);;
let source_class_signature_range_theorems=["SOURCE_CLASS_CTOR_SIGNATURES_RANGE",SOURCE_CLASS_CTOR_SIGNATURES_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CLASS SIGNATURE RANGE VERIFIED] %s\n%!" name)source_class_signature_range_theorems;;
