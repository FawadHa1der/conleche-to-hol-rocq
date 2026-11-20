(* The named root occurrence required by the recursive classifier rules out
   an ordinary callback and gives exact index arity from the actual run. *)
open Con_leche;;
open Source_ordinary_hole_restoration;;
open Source_ordinary_fields;;
open Source_recursive_leaf_arity;;
let SOURCE_NEST_POS_RESTORED_NONORDINARY = prove
 (`!fuel r env ctx prog dep kb e st q.
   source_nestPos r env ctx fuel prog dep kb e st=INR q /\
   source_nestOcc(source_ctxNames ctx)0 0(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q))) ==>
   ~source_kindOrdinary(FST q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]
    SOURCE_ORDINARY_RUN_RESTORED_NO_OCC) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_KIND_ORDINARY_EXACT]);;
let SOURCE_NEST_POS_OCCURRING_LEAF_ARITY = prove
 (`!fuel r env ctx prog dep kb e st q n us cv caps ps fs s cs.
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) /\
   source_nestContainer ctx n=SOME(LENGTH ps,cs) /\
   source_hiAt ctx(LENGTH prog)<=dep /\
   source_nestPos r env ctx fuel prog dep kb e st=INR q /\
   source_nestOcc(source_ctxNames ctx)0 0(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q))) /\
   getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q))))=EConst n us ==>
   LENGTH(getAppArgs(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q)))))=
    LENGTH ps+LENGTH fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;
    `n:kname`;`us:klevel list`;`cv:constant_val`;`caps:ind_caps`;`ps:kexpr list`;`fs:kexpr list`;
    `s:klevel`;`cs:(constant_val#num)list`]SOURCE_NEST_POS_STORED_LEAF_ARITY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]
    SOURCE_NEST_POS_RESTORED_NONORDINARY) THEN
  ASM_REWRITE_TAC[]);;
let source_occurring_leaf_arity_theorems=[
 "SOURCE_NEST_POS_RESTORED_NONORDINARY",SOURCE_NEST_POS_RESTORED_NONORDINARY;
 "SOURCE_NEST_POS_OCCURRING_LEAF_ARITY",SOURCE_NEST_POS_OCCURRING_LEAF_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE OCCURRING LEAF ARITY VERIFIED] %s\n%!" name)source_occurring_leaf_arity_theorems;;
