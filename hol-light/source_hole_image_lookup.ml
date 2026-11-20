(* A successful active-hole lookup restores the same named key and exactly
   its saved parameter count. This connects the guard to restored leaf arity. *)
open Con_leche;;
open Source_nest_context;;
open Source_recursive_occurrence_slots;;
open Source_canonical_context;;
open Source_field_checked;;
let SOURCE_NTH_OPTION_SNOC = prove
 (`!xs:A list. !a i. source_nthOption(APPEND xs[a])i=
   if i=LENGTH xs then SOME a else source_nthOption xs i`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
    REWRITE_TAC[APPEND;LENGTH;SOURCE_NTH_OPTION;LT;LT_SUC;NOT_SUC;SUC_INJ;EL;HD;TL];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
    ASM_REWRITE_TAC[APPEND;LENGTH;SOURCE_NTH_OPTION_CONS;NOT_SUC;SUC_INJ]]);;
let SOURCE_NEST_HOLE_AT_CONS = prove
 (`!ctx prog h i. source_nestHoleAt ctx(CONS h prog)i=
   if i=source_hiAt ctx(LENGTH prog) then SOME h else source_nestHoleAt ctx prog i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_AT;REVERSE;APPEND_ASSOC;SOURCE_NTH_OPTION_SNOC;
    LENGTH_APPEND;SOURCE_ROOT_HOLES_LENGTH;LENGTH_REVERSE;SOURCE_HI_AT] THEN
  ASM_CASES_TAC `source_ctxNumParams ctx<=i` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `(i-source_ctxNumParams ctx=LENGTH(source_ctxNames ctx)+LENGTH(prog:source_nest_hole list)) <=>
      (i=source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)+LENGTH prog)` SUBST1_TAC THENL
     [MP_TAC(REWRITE_RULE[LE_EXISTS](ASSUME `source_ctxNumParams ctx<=i`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `extra:num` SUBST1_TAC) THEN
      REWRITE_TAC[ADD_SUB2;EQ_ADD_LCANCEL];REFL_TAC];
    SUBGOAL_THEN `~(i=source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)+LENGTH(prog:source_nest_hole list))`
      ASSUME_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(source_ctxNumParams ctx<=source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)+LENGTH(prog:source_nest_hole list))` THEN REWRITE_TAC[LE_ADD];ASM_REWRITE_TAC[]]]);;
let SOURCE_NEST_HOLE_IMAGE_LOOKUP = prove
 (`!prog ctx i h. source_nestHoleAt ctx prog i=SOME h ==>
   ?args. source_nestHoleImg ctx prog i=
     SOME(mkAppN(EConst(source_keyName(source_holeKey h))(source_keyLevels(source_holeKey h)))args) /\
    LENGTH args=LENGTH(source_keyArgs(source_holeKey h))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_AT;APPEND_NIL;REVERSE;SOURCE_ROOT_HOLES;SOURCE_NTH_OPTION_MAP] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:kname` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `i-source_ctxNumParams ctx<LENGTH(source_ctxNames ctx) /\
      EL(i-source_ctxNumParams ctx)(source_ctxNames ctx)=n` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `i<source_hiAt ctx 0` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN
      MP_TAC(SPECL[`i:num`;`source_ctxNumParams ctx`;`LENGTH(source_ctxNames ctx)`]SOURCE_BULK_SUB_LT) THEN
      ASM_REWRITE_TAC[];ALL_TAC] THEN
    EXISTS_TAC `source_ctxParams ctx` THEN ASM_REWRITE_TAC[SOURCE_NEST_HOLE_IMG;SOURCE_HOLEKEY;SOURCE_KEYNAME;
      SOURCE_KEYLEVELS;SOURCE_KEYARGS;SOURCE_GET_DEFAULT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_AT_CONS;SOURCE_NEST_HOLE_IMG] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXISTS_TAC `MAP(source_replaceFVars(source_nestHoleImg ctx t))(source_keyArgs(source_holeKey(h:source_nest_hole)))` THEN
    REWRITE_TAC[LENGTH_MAP];ASM_MESON_TAC[]]);;
let source_hole_image_lookup_theorems=[
 "SOURCE_NTH_OPTION_SNOC",SOURCE_NTH_OPTION_SNOC;
 "SOURCE_NEST_HOLE_AT_CONS",SOURCE_NEST_HOLE_AT_CONS;
 "SOURCE_NEST_HOLE_IMAGE_LOOKUP",SOURCE_NEST_HOLE_IMAGE_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HOLE IMAGE LOOKUP VERIFIED] %s\n%!" name)source_hole_image_lookup_theorems;;
