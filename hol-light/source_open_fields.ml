(* Reopening a telescope with annotated variables preserves its closed
   reading. Field annotations are read in their actual successive depths. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_hole_telescope;;
open Source_normal_telescope;;
let SOURCE_OPEN_FIELDS_READING = prove
 (`!n e d fvs body. source_frame d e /\ source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_readAt d e=source_mkPis(source_readFields d(MAP source_fvarTypeD fvs))(source_readAt(d+n)body)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `fvs:kexpr list=[]` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[MAP;SOURCE_READ_FIELDS;SOURCE_MK_PIS;ADD_CLAUSES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `fvs=CONS(EFVar d a0)(FST(q:kexpr list#kexpr))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_inst1(EFVar d a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_FRAMED_PI_READING;MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_MK_PIS] THEN
  AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1(EFVar d a0)0 a1`;`SUC d`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`]) THEN
  ASM_REWRITE_TAC[PAIR;ADD_CLAUSES] THEN ASM_MESON_TAC[PAIR]);;
let source_open_fields_theorems = ["SOURCE_OPEN_FIELDS_READING",SOURCE_OPEN_FIELDS_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE OPEN FIELDS VERIFIED] %s\n%!" name)source_open_fields_theorems;;
