(* Actual constructor installation preserves the prior raw named readings,
   through the precise former and constructor assignments. *)
open Con_leche;;
open Source_ctor_installed_values;;
open Source_ctor_native_install;;
open Source_resolution_fields;;
let SOURCE_RETAINED_NAMES_TRANS = prove
 (`!before env middle out after final.
   source_retainedNames before env middle out /\ source_retainedNames middle out after final ==>
   source_retainedNames before env after final`,
  REWRITE_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED] THEN MESON_TAC[]);;
let SOURCE_CONSTRUCTED_CTORS_RETAINED_NAMES = prove
 (`!S cval env next out ctx iws p outs.
   source_formersFresh out(MAP FST(source_allCtors p)) ==>
   source_retainedNames next out(source_recordedCtorReadings S cval env next out ctx iws p outs)
    (source_consSumCtors(source_bs_nP p)(source_allCtors p)out)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED] THEN
  X_GEN_TAC `n:kname` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?ci:constant_info. Env_find out n=SOME ci` (X_CHOOSE_TAC `ci:constant_info`) THENL
   [ASM_MESON_TAC[cases "option"];ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTORS_LOOKUP_GROWTH;SOURCE_LOOKUP_GROWTH];
    ASM_MESON_TAC[SOURCE_RECORDED_CTOR_READINGS_OLD]]);;
let SOURCE_ACCEPTED_CTORS_PRIOR_NAMES = prove
 (`!S cval env r p isRec out cvs p1 cr css sorts ctx iws outs.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) ==>
   source_retainedNames cval env
    (source_recordedCtorReadings S cval env(source_recordedFormerReadings S cval env ctx iws p1 outs cvs)out ctx iws p1 outs)
    (source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RETAINED_NAMES_TRANS THEN
  MAP_EVERY EXISTS_TAC[`source_recordedFormerReadings S cval env ctx iws p1 outs cvs`;`out:kenv`] THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_FORMER_READINGS] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
      `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;
      `iws:(kname->num)->num->num`;`source_recordedFields ctx p1 outs`;`source_recordedResults ctx p1 outs`]
      SOURCE_ACCEPTED_FORMERS_RETAINED) THEN ASM_REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_RECORDED_RESULTS] THEN MESON_TAC[];
    MATCH_MP_TAC SOURCE_CONSTRUCTED_CTORS_RETAINED_NAMES THEN
    MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `cr:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[]]);;
let source_ctor_retained_names_theorems=[
 "SOURCE_RETAINED_NAMES_TRANS",SOURCE_RETAINED_NAMES_TRANS;
 "SOURCE_CONSTRUCTED_CTORS_RETAINED_NAMES",SOURCE_CONSTRUCTED_CTORS_RETAINED_NAMES;
 "SOURCE_ACCEPTED_CTORS_PRIOR_NAMES",SOURCE_ACCEPTED_CTORS_PRIOR_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR RETAINED NAMES VERIFIED] %s\n%!" name)source_ctor_retained_names_theorems;;
