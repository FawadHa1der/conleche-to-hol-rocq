(* Reopening the actual framed positivity product path reaches exactly
   its restored leaf, with the same ordered product domains. *)
open Con_leche;;
open Source_positivity_scoped_leaf;;
open Source_restored_binder_opening;;
open Source_opened_placeholders;;
open Source_class_generate;;
open Source_parameter_specialization;;
let SOURCE_POS_SCOPED_PATH_OPENING = prove
 (`!ctx prog d nf leafDepth leaf. source_posScopedPath ctx prog d nf leafDepth leaf ==>
   !f dt. (!i h. f i=SOME h ==> source_bvarBound h=0) /\
    (!i. f(d+i)=SOME(EFVar(dt+i)(ESort LZero))) ==>
   ?k ds. leafDepth=d+k /\ LENGTH ds=k /\
    source_targetPiDomsWith(source_openPhs k dt)(source_replaceFVars f nf)=SOME ds /\
    source_instPisWith(source_openPhs k dt)(source_replaceFVars f nf)=SOME(source_replaceFVars f leaf)`,
  MATCH_MP_TAC(derive_strong_induction(SOURCE_POS_SCOPED_PATH_RULES,SOURCE_POS_SCOPED_PATH_INDUCT)) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `0` THEN EXISTS_TAC `[]:kexpr list` THEN
    REWRITE_TAC[ADD_CLAUSES;LENGTH;SOURCE_OPEN_PHS;SOURCE_TARGET_PI_DOMS_WITH;SOURCE_INST_PIS_WITH];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:num->kexpr option)d=SOME(EFVar dt(ESort LZero))` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
    SUBGOAL_THEN `source_bvarBound nb=0` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_POS_SCOPED_PATH_FRAME;SOURCE_FRAME];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`f:num->kexpr option`;`SUC dt`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num`(X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `SUC k` THEN EXISTS_TAC `CONS(source_replaceFVars f A)ds` THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;LENGTH;SOURCE_OPEN_PHS;SOURCE_REPLACE_FVARS;SOURCE_TARGET_PI_DOMS_WITH;SOURCE_INST_PIS_WITH] THEN
    SUBGOAL_THEN `source_inst1(EFVar dt(ESort LZero))0(source_replaceFVars f(source_abstract1 d 0 nb))=
      source_replaceFVars f nb` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_RESTORED_ABSTRACT_SAME THEN ASM_REWRITE_TAC[LE_REFL];
      ASM_REWRITE_TAC[SOURCE_OPTION_MAP]]]);;
let source_positivity_path_opening_theorems=["SOURCE_POS_SCOPED_PATH_OPENING",SOURCE_POS_SCOPED_PATH_OPENING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY PATH OPENING VERIFIED] %s\n%!" name)source_positivity_path_opening_theorems;;
