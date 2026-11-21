(* Stored fields select the same raw row and normalized output as the
   finite executable constructor-value assignment. *)
open Con_leche;;
open Source_recorded_ctor_value_law;;
open Source_recursive_reading_table;;
open Source_ctor_entry_unique;;
let SOURCE_RECORDED_VALUE_ROW = prove
 (`!ctx p outs m j fs.
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==>
   ?cv nf ks closed.
    source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
    source_nthOption(source_getDefault outs m[])j=SOME(ks,closed) /\
    fs=source_readCtorFields(source_hiAt ctx 0)nf closed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_ctorFields(source_hiAt ctx 0)
    (source_ms_ctors(source_blockMemberAt p m))(source_getDefault outs m[]))j=SOME fs` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nthOption(source_recordedFields ctx p outs m)j=SOME fs` THEN
    REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_BOUNDED_CTOR_FIELDS;
     EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`);SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL[`source_ms_ctors(source_blockMemberAt p m)`;`source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[]`;
   `source_hiAt ctx 0`;`j:num`;`fs:kexpr list`]SOURCE_CTOR_FIELDS_INVERSE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[FST;SND]);;
let SOURCE_RECORDED_VALUE_ENTRY = prove
 (`!p outs m j cv nf ks closed.
   m<LENGTH(source_bs_members p) /\ source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf) /\
   source_nthOption(source_getDefault outs m[])j=SOME(ks,closed) ==>
   MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p outs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_getDefault(source_getDefault(outs:((source_nest_kind list#kexpr)list)list)m[])j([],EBVar 0)=(ks,closed)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GET_DEFAULT_NTH THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CTOR_ENTRIES_MEMBER;SND] THEN
  UNDISCH_TAC `source_nthOption(source_ms_ctors(source_blockMemberAt p m))j=SOME(cv,nf)` THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[FST;SND]);;
let SOURCE_RECORDED_VALUE_SELECTED = prove
 (`!S cval env next out ctx iws p outs cv nf m j closed phi.
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p outs) ==>
   source_recordedCtorReadings S cval env next out ctx iws p outs(cv_name cv)phi=
    source_namedRecordedCtor S cval env next out ctx iws p outs cv nf j closed phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;`out:kenv`;
    `ctx:source_nest_ctx`;`iws:(kname->num)->num->num`;`p:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `cv:constant_val`;`nf:num`;`phi:kname->num`]SOURCE_RECORDED_CTOR_READINGS_MEMBER) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CTOR_ENTRY_STORED];DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SOURCE_RECORDED_CTOR_VALUE_RUN THEN EXISTS_TAC `m:num` THEN
  MATCH_MP_TAC SOURCE_RECORDED_CTOR_EXACT_SELECTION THEN ASM_REWRITE_TAC[]);;
let source_recorded_ctor_value_selection_theorems=[
 "SOURCE_RECORDED_VALUE_ROW",SOURCE_RECORDED_VALUE_ROW;
 "SOURCE_RECORDED_VALUE_ENTRY",SOURCE_RECORDED_VALUE_ENTRY;
 "SOURCE_RECORDED_VALUE_SELECTED",SOURCE_RECORDED_VALUE_SELECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED CTOR VALUE SELECTION VERIFIED] %s\n%!" name)source_recorded_ctor_value_selection_theorems;;
