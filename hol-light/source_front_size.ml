(* Exact synthesis count for the source preparation front. *)
open Con_leche;;
open Source_prepare_front;;
open Source_front_shape;;
let SOURCE_PICK_LENGTH = prove
 (`!ds n. LENGTH ds=if FST(source_pick n ds)=NONE then LENGTH(SND(source_pick n ds)) else SUC(LENGTH(SND(source_pick n ds)))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_PICK;FST;SND;LENGTH];
    GEN_TAC THEN REWRITE_TAC[SOURCE_PICK] THEN ASM_CASES_TAC `source_declares n h` THEN ASM_REWRITE_TAC[FST;SND;LENGTH;distinctness "option"] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:kname`) THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let SOURCE_FRONT_SIZE = prove
 (`!pre ds. LENGTH(APPEND(FST(source_front pre ds))(SND(source_front pre ds)))=LENGTH ds+LENGTH(source_frontExtra pre ds)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FRONT;SOURCE_FRONT_EXTRA;FST;SND;APPEND;LENGTH;ADD_CLAUSES];
    GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `SND(source_pick(source_preludeKey h)ds)`) THEN
    REWRITE_TAC[LENGTH_APPEND] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`ds:kdeclaration list`;`source_preludeKey h`]SOURCE_PICK_LENGTH) THEN
    REWRITE_TAC[SOURCE_FRONT;SOURCE_FRONT_EXTRA;LET_DEF;LET_END_DEF;FST;SND;LENGTH_APPEND;LENGTH] THEN
    STRUCT_CASES_TAC(ISPEC `FST(source_pick(source_preludeKey h)ds)`(cases "option")) THEN
    ASM_REWRITE_TAC[LENGTH;distinctness "option";ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let source_front_size_theorems = [
 "SOURCE_PICK_LENGTH",SOURCE_PICK_LENGTH;
 "SOURCE_FRONT_SIZE",SOURCE_FRONT_SIZE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FRONT SIZE VERIFIED] %s\n%!" name)source_front_size_theorems;;
