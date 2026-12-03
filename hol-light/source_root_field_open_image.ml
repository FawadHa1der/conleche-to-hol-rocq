(* The actual root hole restores the canonical current-block key beneath
   any enclosing groups and subsequently opened constructor fields. *)
open Con_leche;;
open Source_hole_image_lookup;;
open Source_hole_readback;;
open Source_positivity_hole_cases;;
open Source_field_open_images;;
open Source_recursive_occurrence_slots;;
open Source_nest_records;;
open Source_nest_context;;
open Source_canonical_context;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_bulk_syntax;;
let SOURCE_ROOT_HOLE_EXACT_KEY = prove
 (`!ctx slot h. source_nestHoleAt ctx[]slot=SOME h ==>
   slot<source_hiAt ctx 0 /\
   MEM(source_keyName(source_holeKey h))(source_ctxNames ctx) /\
   source_nestHoleImg ctx[]slot=
    SOME(mkAppN(EConst(source_keyName(source_holeKey h))(MAP LParam(source_ctxLps ctx)))(source_ctxParams ctx))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx<=slot` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nestHoleAt ctx[]slot=SOME h`) THEN MESON_TAC[SOURCE_NEST_HOLE_RANGE];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_NEST_HOLE_AT;REVERSE;APPEND_NIL;SOURCE_ROOT_HOLES;
    SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME;ASSUME `source_ctxNumParams ctx<=slot`]
   (ASSUME `source_nestHoleAt ctx[]slot=SOME h`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `slot-source_ctxNumParams ctx<LENGTH(source_ctxNames ctx) /\
   EL(slot-source_ctxNumParams ctx)(source_ctxNames ctx)=n` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nthOption(source_ctxNames ctx)(slot-source_ctxNumParams ctx)=SOME n`) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `slot<source_hiAt ctx 0` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN
    MP_TAC(SPECL[`slot:num`;`source_ctxNumParams ctx`;`LENGTH(source_ctxNames ctx)`]SOURCE_BULK_SUB_LT) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_NEST_HOLE_IMG;SOURCE_GET_DEFAULT] THEN
  MP_TAC(ASSUME `source_nthOption(source_ctxNames ctx)(slot-source_ctxNumParams ctx)=SOME n`) THEN
  MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]);;
let SOURCE_ROOT_FIELD_OPEN_IMAGE = prove
 (`!ctx prog slot h f d dt.
   source_nestHoleAt ctx[]slot=SOME h /\ source_hiAt ctx(LENGTH prog)<=d /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) ==>
   MEM(source_keyName(source_holeKey h))(source_ctxNames ctx) /\
   source_fieldOpenImages f d dt slot=
    SOME(mkAppN(EConst(source_keyName(source_holeKey h))(MAP LParam(source_ctxLps ctx)))(source_ctxParams ctx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`slot:num`;`h:source_nest_hole`]SOURCE_ROOT_HOLE_EXACT_KEY) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_ASSOC] THEN
    MP_TAC(REWRITE_RULE[SOURCE_HI_AT;ADD_CLAUSES](ASSUME `slot<source_hiAt ctx 0`)) THEN
    MESON_TAC[LTE_TRANS;LE_ADD];ALL_TAC] THEN
  SUBGOAL_THEN `slot<d` ASSUME_TAC THENL
   [MP_TAC(ASSUME `slot<source_hiAt ctx(LENGTH(prog:source_nest_hole list))`) THEN
    MP_TAC(ASSUME `source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d`) THEN MESON_TAC[LTE_TRANS];ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ASM_SIMP_TAC[SOURCE_FIELD_OPEN_IMAGES]] THEN
  MP_TAC(SPECL[`prog:source_nest_hole list`;`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`slot:num`]
   SOURCE_NEST_HOLE_IMG_APPEND) THEN REWRITE_TAC[LENGTH;APPEND_NIL] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_root_field_open_image_theorems=[
 "SOURCE_ROOT_HOLE_EXACT_KEY",SOURCE_ROOT_HOLE_EXACT_KEY;
 "SOURCE_ROOT_FIELD_OPEN_IMAGE",SOURCE_ROOT_FIELD_OPEN_IMAGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT FIELD OPEN IMAGE VERIFIED] %s\n%!" name)source_root_field_open_image_theorems;;
