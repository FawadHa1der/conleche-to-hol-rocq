(* Positivity changes field domains, while the opened return expression
   remains the original one. Its closed argument list is recovered exactly. *)
open Con_leche;;
open Source_ctor_opened_tail;;
open Source_telescope_read;;
open Source_crest_field_reading;;
open Source_nest_frames;;
open Source_stored_canonical_telescope;;
let SOURCE_OPENED_CTOR_RESULTS = prove
 (`!n e d fvs body. source_frame d e /\ source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_readCtorResults d n e=MAP(source_readAt(d+n))(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`n:num`;`e:kexpr`;`source_readFields d(MAP source_fvarTypeD fvs)`;`source_readAt(d+n)body`]
    SOURCE_READ_CTOR_EXACT) THEN
  ASM_SIMP_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_OPEN_FIELDS_READING;SOURCE_READ_APP_ARGS] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];MESON_TAC[]]);;
let SOURCE_NORMAL_CREST_RESULTS = prove
 (`!n ctx r env fuel prog hi crest st ks nds body st'.
   source_whnfFrames r env /\ source_frame hi crest /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi n 0 crest st=INR(ks,(nds,(body,st'))) ==>
   source_readCtorResults hi n(source_closeTelescope nds hi body)=source_readCtorResults hi n crest /\
   source_readCtorResults hi n crest=MAP(source_readAt(hi+n))(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`source_nestPos r env ctx fuel`;`prog:source_nest_hole list`;`hi:num`;`0`;
    `crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]
    SOURCE_NEST_FIELDS_OPENED_TAIL) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_TAC `fvs:kexpr list`) THEN
  MP_TAC(SPECL[`n:num`;`crest:kexpr`;`hi:num`;`fvs:kexpr list`;`body:kexpr`]SOURCE_OPENED_CTOR_RESULTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_rawFieldFrames hi nds /\ source_frame(hi+n)body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
      `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
      `nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL[`hi:num`;`n:num`;`source_closeTelescope nds hi body`;`source_readFields hi nds`;`source_readAt(hi+n)body`]
    SOURCE_READ_CTOR_EXACT) THEN
  ASM_SIMP_TAC[SOURCE_READ_FIELDS_LENGTH;SOURCE_READ_CLOSE_TELESCOPE;SOURCE_READ_APP_ARGS] THEN MESON_TAC[]);;
let SOURCE_BOUND_CREST_CANON_RESULTS = prove
 (`!names us ds hs raw crest canon d nf.
   source_boundVariables(APPEND ds hs) /\ source_nestCrest names us ds hs raw=SOME crest /\
   source_nestCanonCrest names us(LENGTH ds)raw=SOME canon ==>
   source_readCtorResults d nf crest=source_readCtorResults d nf canon`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt d crest=source_readAt d canon` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUND_CREST_CANON_READING THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`hs:kexpr list`;`raw:kexpr`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SOURCE_READ_CTOR_RESULTS;SOURCE_READ_CTOR_PARTS]]);;
let source_normal_crest_results_theorems=[
 "SOURCE_OPENED_CTOR_RESULTS",SOURCE_OPENED_CTOR_RESULTS;
 "SOURCE_NORMAL_CREST_RESULTS",SOURCE_NORMAL_CREST_RESULTS;
 "SOURCE_BOUND_CREST_CANON_RESULTS",SOURCE_BOUND_CREST_CANON_RESULTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NORMAL CREST RESULTS VERIFIED] %s\n%!" name)source_normal_crest_results_theorems;;
