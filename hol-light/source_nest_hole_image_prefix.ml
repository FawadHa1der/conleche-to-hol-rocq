(* Exact syntax restored at a group hole. Later groups may be present,
   but parameters bounded below the group are restored by its own base. *)
open Con_leche;;
open Source_nest_records;;
open Source_nest_context;;
open Source_block_telescope;;
open Source_hole_image_lookup;;
open Source_hole_readback;;
let SOURCE_HI_AT_APPEND_SUFFIX = prove
 (`!ctx prefix prog. source_hiAt ctx(LENGTH(APPEND prefix prog))=
   source_hiAt ctx(LENGTH prog)+LENGTH prefix`,
  REWRITE_TAC[SOURCE_HI_AT;LENGTH_APPEND] THEN REWRITE_TAC[ADD_AC]);;
let SOURCE_NEST_HOLE_IMAGE_PREFIX = prove
 (`!prefix ctx prog j found.
   ALL(\q. ALL(\e. source_fvarRange e<=source_hiAt ctx(LENGTH prog))(source_keyArgs(source_holeKey q)))prefix /\
   source_nthOption(REVERSE prefix)j=SOME found ==>
   source_nestHoleImg ctx(APPEND prefix prog)(source_hiAt ctx(LENGTH prog)+j)=
    SOME(mkAppN(EConst(source_keyName(source_holeKey found))(source_keyLevels(source_holeKey found)))
      (MAP(source_replaceFVars(source_nestHoleImg ctx prog))(source_keyArgs(source_holeKey found))))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[REVERSE;SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;REVERSE;SOURCE_NTH_OPTION_SNOC;LENGTH_REVERSE] THEN
  ASM_CASES_TAC `j=LENGTH(t:source_nest_hole list)` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `h:source_nest_hole=found` ASSUME_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
    ASM_REWRITE_TAC[APPEND;SOURCE_NEST_HOLE_IMG;SOURCE_HI_AT_APPEND_SUFFIX] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_NEST_HOLE_REPLACE_APPEND THEN ASM_MESON_TAC[ALL_MEM];
    ASM_REWRITE_TAC[APPEND;SOURCE_NEST_HOLE_IMG;SOURCE_HI_AT_APPEND_SUFFIX;EQ_ADD_LCANCEL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_nest_hole_image_prefix_theorems=[
 "SOURCE_HI_AT_APPEND_SUFFIX",SOURCE_HI_AT_APPEND_SUFFIX;
 "SOURCE_NEST_HOLE_IMAGE_PREFIX",SOURCE_NEST_HOLE_IMAGE_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NEST HOLE IMAGE PREFIX VERIFIED] %s\n%!" name)source_nest_hole_image_prefix_theorems;;
