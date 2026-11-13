(* Exact paired field/result rows computed from corresponding checked
   constructor records, with the source field count retained. *)
open Con_leche;;
open Source_constructor_closed_list;;
let SOURCE_CTOR_READINGS = new_definition
 `source_ctorReadings d (cs:(constant_val#num)list)(outs:(source_nest_kind list#kexpr)list)=MAP(\cq.
   (source_readCtorFields d(SND(FST cq))(SND(SND cq)),
    source_readCtorResults d(SND(FST cq))(SND(SND cq))))(source_zip cs outs)`;;
let SOURCE_CTOR_FIELDS = new_definition
 `source_ctorFields d cs outs=MAP FST(source_ctorReadings d cs outs)`;;
let SOURCE_CTOR_RESULTS = new_definition
 `source_ctorResults d cs outs=MAP SND(source_ctorReadings d cs outs)`;;
let SOURCE_CTOR_READINGS_CLOSED = prove
 (`!cs outs d lo hi. ALL2(source_ctorRecordClosed d lo hi)cs outs ==>
   ALL(\q. source_teleNoHoles(source_closedHoles d lo hi)(FST q) /\
    ALL(source_noHoles(source_afterHoles(source_closedHoles d lo hi)(FST q)))(SND q))(source_ctorReadings d cs outs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `outs:(source_nest_kind list#kexpr)list`(cases "list")) THEN
  REWRITE_TAC[ALL2;SOURCE_CTOR_READINGS;SOURCE_ZIP;MAP;ALL;FST;SND;SOURCE_CTOR_RECORD_CLOSED] THEN
  ASM_MESON_TAC[SOURCE_CTOR_READINGS]);;
let SOURCE_CLOSED_ROW_AT = prove
 (`!rows p j fs. ALL(\q. source_teleNoHoles p(FST q) /\
    ALL(source_noHoles(source_afterHoles p(FST q)))(SND q))rows /\
   source_nthOption(MAP FST rows)j=SOME fs ==>
   source_teleNoHoles p fs /\ ALL(source_noHoles(source_afterHoles p fs))(source_getDefault(MAP SND rows)j[])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH_MAP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_teleNoHoles p(FST(EL j rows)) /\ ALL(source_noHoles(source_afterHoles p(FST(EL j rows))))(SND(EL j rows))`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(\q. source_teleNoHoles p(FST q) /\ ALL(source_noHoles(source_afterHoles p(FST q)))(SND q))rows` THEN
    REWRITE_TAC[GSYM ALL_EL] THEN DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `EL j(MAP FST(rows:(kexpr list#kexpr list)list))=fs:kexpr list` THEN ASM_SIMP_TAC[EL_MAP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[SOURCE_GET_DEFAULT;LENGTH_MAP;EL_MAP]);;
let SOURCE_CTOR_ROW_AT = prove
 (`!cs outs d lo hi j fs. ALL2(source_ctorRecordClosed d lo hi)cs outs /\
   source_nthOption(source_ctorFields d cs outs)j=SOME fs ==>
   source_teleNoHoles(source_closedHoles d lo hi)fs /\
   ALL(source_noHoles(source_afterHoles(source_closedHoles d lo hi)fs))(source_getDefault(source_ctorResults d cs outs)j[])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_FIELDS;SOURCE_CTOR_RESULTS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_CLOSED_ROW_AT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CTOR_READINGS_CLOSED THEN ASM_REWRITE_TAC[]);;
let SOURCE_CTOR_ZERO_FIELDS = prove
 (`!d e. source_readCtorFields d 0 e=[]`,
  REWRITE_TAC[SOURCE_READ_CTOR_FIELDS;SOURCE_READ_CTOR_PARTS;SOURCE_STRIP_PIS;FST]);;
let SOURCE_CTOR_SINGLE_ZERO_ROW = prove
 (`!d cv q. source_ctorFields d[cv,0][q]=[[]]`,
  REWRITE_TAC[SOURCE_CTOR_FIELDS;SOURCE_CTOR_READINGS;SOURCE_ZIP;MAP;FST;SND;SOURCE_CTOR_ZERO_FIELDS]);;
let source_constructor_rows_theorems=[
 "SOURCE_CTOR_READINGS_CLOSED",SOURCE_CTOR_READINGS_CLOSED;
 "SOURCE_CLOSED_ROW_AT",SOURCE_CLOSED_ROW_AT;
 "SOURCE_CTOR_ROW_AT",SOURCE_CTOR_ROW_AT;
 "SOURCE_CTOR_ZERO_FIELDS",SOURCE_CTOR_ZERO_FIELDS;
 "SOURCE_CTOR_SINGLE_ZERO_ROW",SOURCE_CTOR_SINGLE_ZERO_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONSTRUCTOR ROWS VERIFIED] %s\n%!" name)source_constructor_rows_theorems;;
