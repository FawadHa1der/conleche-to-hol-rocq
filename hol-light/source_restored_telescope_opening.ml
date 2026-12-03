(* Exact syntactic reopening of the restored normalized telescope. The
   supplied image at each fresh binder is the actual erased generator variable. *)
open Con_leche;;
open Source_restored_binder_opening;;
open Source_opened_placeholders;;
open Source_generated_closure;;
open Source_class_generate;;
let SOURCE_RESTORED_TELESCOPE_DOMAINS = prove
 (`!nds f hi dt body.
   ALL(\e. source_bvarBound e=0)nds /\ source_bvarBound body=0 /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<LENGTH nds ==> f(hi+i)=SOME(EFVar(dt+i)(ESort LZero))) ==>
   source_targetPiDomsWith(source_openPhs(LENGTH nds)dt)
    (source_replaceFVars f(source_closeTelescope nds hi body))=SOME(MAP(source_replaceFVars f)nds)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;SOURCE_OPEN_PHS;SOURCE_CLOSE_TELESCOPE;SOURCE_TARGET_PI_DOMS_WITH;MAP];
    POP_ASSUM(LABEL_TAC "opening_IH")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:num->kexpr option)hi=SOME(EFVar dt(ESort LZero))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LENGTH;LT_0;ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_bvarBound(source_closeTelescope(t:kexpr list)(SUC hi)body)=0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TELESCOPE_BVAR_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[LENGTH;SOURCE_OPEN_PHS;SOURCE_CLOSE_TELESCOPE;SOURCE_REPLACE_FVARS;SOURCE_TARGET_PI_DOMS_WITH;MAP] THEN
  SUBGOAL_THEN `source_inst1(EFVar dt(ESort LZero))0
    (source_replaceFVars f(source_abstract1 hi 0(source_closeTelescope t(SUC hi)body)))=
    source_replaceFVars f(source_closeTelescope t(SUC hi)body)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_RESTORED_ABSTRACT_SAME THEN ASM_REWRITE_TAC[LE_REFL];ALL_TAC] THEN
  REMOVE_THEN "opening_IH"(MP_TAC o SPECL[`f:num->kexpr option`;`SUC hi`;`SUC dt`;`body:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN ASM_REWRITE_TAC[LENGTH;LT_SUC;ADD_CLAUSES];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SOURCE_OPTION_MAP]]);;
let source_restored_telescope_opening_theorems=["SOURCE_RESTORED_TELESCOPE_DOMAINS",SOURCE_RESTORED_TELESCOPE_DOMAINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED TELESCOPE OPENING VERIFIED] %s\n%!" name)source_restored_telescope_opening_theorems;;
