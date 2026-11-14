(* The operator's ordinary-reading invariant is derived from the actual
   normalized domains, no-occurrence guards, and U4 dependency checks. *)
open Con_leche;;
open Source_prefix_weakening;;
open Source_recursive_unused_normal;;
open Source_recursive_field_agreement;;
open Source_recursive_ordinary_rows;;
let SOURCE_NORMAL_ORDINARY_READINGS = prove
 (`!fs np k body names ord S cval env phi.
   source_rawFieldFrames(np+k)fs /\ source_frame(np+k+LENGTH fs)body /\
   (!l f. source_nthOption fs l=SOME f /\ ord l ==> ~source_nestOcc names np(np+k)f) /\
   (!j. j<LENGTH fs /\ ~ord j ==> ~source_structUsedLater(source_closeTelescope fs(np+k)body)0 j) ==>
   source_ordinaryReadings S cval env phi k ord 0(source_readFields(np+k)fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ORDINARY_READINGS;ADD_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC[`l:num`;`f:kexpr`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `l<LENGTH(fs:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(fs:kexpr list)l=SOME(EL l fs)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_OPTION];ALL_TAC] THEN
  SUBGOAL_THEN `f=source_readAt(np+k+l)(EL l fs)` SUBST1_TAC THENL
   [MP_TAC(SPECL[`fs:kexpr list`;`np+k`;`l:num`;`EL l(fs:kexpr list)`]SOURCE_READ_FIELDS_NTH) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[injectivity "option";ADD_ASSOC];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_U4_ORDINARY_FIELD_READING THEN EXISTS_TAC `ord:num->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_NO_HOLES THEN EXISTS_TAC `names:kname list` THEN
    SUBGOAL_THEN `source_frame(np+k+l)(EL l fs)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`fs:kexpr list`;`np+k`;`l:num`]SOURCE_RAW_FIELD_FRAME_ENTRY) THEN
      ASM_REWRITE_TAC[ADD_ASSOC];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];
    REWRITE_TAC[ADD_ASSOC] THEN MATCH_MP_TAC SOURCE_U4_NORMAL_IGNORED THEN MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`body:kexpr`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN ASM_MESON_TAC[LT_TRANS]]);;
let SOURCE_CHECKED_FIELDS_ORDINARY_READINGS = prove
 (`!n ctx r checkEnv fuel prog np k cur st ks nds body st' S cval env phi.
   source_whnfFrames r checkEnv /\ source_frame(np+k)cur /\ source_ctxNumParams ctx=np /\
   source_hiAt ctx(LENGTH prog)=np+k /\
   source_nestFields(source_nestPos r checkEnv ctx fuel)prog(np+k)n 0 cur st=INR(ks,(nds,(body,st'))) /\
   (!j. j<n /\ ~source_kindOrdinary(source_getDefault ks j SourceOrdinary) ==>
     ~source_structUsedLater(source_closeTelescope nds(np+k)body)0 j) ==>
   source_ordinaryReadings S cval env phi k(\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))0
     (source_readFields(np+k)nds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames(np+k)nds /\ source_frame(np+k+n)body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;`fuel:num`;
      `prog:source_nest_hole list`;`np+k`;`0`;`cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
      `nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;ADD_ASSOC];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NORMAL_ORDINARY_READINGS THEN
  MAP_EVERY EXISTS_TAC[`body:kexpr`;`source_ctxNames ctx`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`l:num`;`f:kexpr`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;`fuel:num`;
    `prog:source_nest_hole list`;`np+k`;`0`;`cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
    `nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`l:num`;`f:kexpr`]SOURCE_NEST_FIELDS_ORDINARY_ENTRY) THEN
  ASM_REWRITE_TAC[]);;
let source_recursive_ordinary_readings_theorems = [
 "SOURCE_NORMAL_ORDINARY_READINGS",SOURCE_NORMAL_ORDINARY_READINGS;
 "SOURCE_CHECKED_FIELDS_ORDINARY_READINGS",SOURCE_CHECKED_FIELDS_ORDINARY_READINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE ORDINARY READINGS VERIFIED] %s\n%!" name)source_recursive_ordinary_readings_theorems;;
