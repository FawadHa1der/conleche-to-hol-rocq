(* Actual recursor pins and the positive former-count guard guarantee an
   accepted signature check from which the shared prefix bounds are read. *)
open Con_leche;;
open Source_rec_stage;;
let SOURCE_REC_PINS_EMPTY_FORMERS = prove
 (`!p block out. source_bs_recs p=[] /\ source_targetRecPins p block=INR out ==> source_blockK p=0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_REC_PINS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `source_blockRecNameSetOk(source_blockWithRecs p(FILTER(\rc. source_rs_tgt rc<source_blockK p)(source_bs_recs p)))` THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_REC_NAME_SET_OK;SOURCE_BLOCK_WITH_RECS;SOURCE_BS_RECS;SOURCE_BS_MEMBERS;
    LET_DEF;LET_END_DEF;FILTER;MAP;LENGTH_MAP;LENGTH;SOURCE_BLOCK_K] THEN MESON_TAC[]);;
let SOURCE_GEN_REC_CHECK_PINS = prove
 (`!r env p nested params tbl rd ms cvs block out. source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ?u. source_targetRecPins p block=INR u`,
  REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_GEN_REC_NONEMPTY = prove
 (`!r env p nested params tbl rd ms cvs block out. source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ~(source_bs_recs p=[])`,
  MESON_TAC[SOURCE_GEN_REC_CHECK_GUARDS;SOURCE_GEN_REC_CHECK_PINS;SOURCE_REC_PINS_EMPTY_FORMERS;LT_REFL]);;
let SOURCE_CLASS_REC_TYS_FIRST = prove
 (`!rcs r env g k cvs cs gens. ~(rcs=[]) /\ source_classRecTysOk r env g k rcs cvs cs=INR gens ==>
   ?rc cvi c cv. source_classRecTyOk r env g k rc cvi c=INR cv`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[];ALL_TAC] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN
  STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let source_rec_nonempty_theorems=[
 "SOURCE_REC_PINS_EMPTY_FORMERS",SOURCE_REC_PINS_EMPTY_FORMERS;
 "SOURCE_GEN_REC_CHECK_PINS",SOURCE_GEN_REC_CHECK_PINS;
 "SOURCE_GEN_REC_NONEMPTY",SOURCE_GEN_REC_NONEMPTY;
 "SOURCE_CLASS_REC_TYS_FIRST",SOURCE_CLASS_REC_TYS_FIRST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REC NONEMPTY VERIFIED] %s\n%!" name)source_rec_nonempty_theorems;;
