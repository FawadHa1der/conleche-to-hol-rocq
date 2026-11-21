(* Successful source constructor checking determines every erased payload
   from its actual result indices, after a fitting parameter prefix. *)
open Con_leche;;
open Source_sum_ctor_parameter_frame;;
open Source_recorded_field_bounds;;
let SOURCE_OPEN_READ_CTOR_RESULTS = prove
 (`!n e d fvs body. source_frame d e /\ source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_readCtorResults d n e=MAP(source_readAt(d+n))(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`n:num`;`e:kexpr`;`source_readFields d(MAP source_fvarTypeD fvs)`;`source_readAt(d+n)body`]
    SOURCE_READ_CTOR_EXACT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;SOURCE_OPEN_FIELDS_READING];
    REWRITE_TAC[SOURCE_READ_APP_ARGS] THEN MESON_TAC[]]);;
let SOURCE_SUM_CTOR_PAYLOAD_UNIQUE = prove
 (`!S cval env phi r support t lps np ni s prop cv nf cvTa checked pvs tail fvs body rho values xs ys.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkSumCtor r support env t lps np ni s prop T cv nf cvTa=INR checked /\ Level_eval phi s=0 /\
   source_openPisAtFvars np(cv_type cv)0=SOME(pvs,tail) /\ source_openPisAtFvars nf tail np=SOME(fvs,body) /\
   source_spineFit S cval env phi rho(source_formerParameters np cv)values /\
   source_spineFit S cval env phi(source_consValues values rho)(source_readCtorFields np nf tail)xs /\
   source_spineFit S cval env phi(source_consValues values rho)(source_readCtorFields np nf tail)ys /\
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues values rho)))
     (source_drop np(source_readCtorResults np nf tail))=
   MAP(\a. interp S cval env a phi(source_consValues ys(source_consValues values rho)))
     (source_drop np(source_readCtorResults np nf tail)) ==>
   xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi(source_consValues values rho)np tail` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SUM_CTOR_PARAMETER_FRAME THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`support:kenv`;`t:kname`;`lps:kname list`;`ni:num`;`s:klevel`;`prop:bool`;`T`;
      `cv:constant_val`;`nf:num`;`cvTa:constant_val`;`checked:constant_val#klevel list`;`pvs:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame np tail` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields np nf tail=source_readFields np(MAP source_fvarTypeD fvs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_READ_CTOR_FIELDS THEN EXISTS_TAC `body:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorResults np nf tail=MAP(source_readAt(np+nf))(getAppArgs body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_READ_CTOR_RESULTS THEN EXISTS_TAC `fvs:kexpr list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `source_readCtorFields np nf tail=source_readFields np(MAP source_fvarTypeD fvs)`]) THEN
  MATCH_MP_TAC SOURCE_OPENED_FIELD_RECOVERY THEN
  MAP_EVERY EXISTS_TAC[`nf:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `tail:kexpr`;`np:num`;`fvs:kexpr list`;`body:kexpr`;`source_drop np(getAppArgs body)`;`source_consValues values rho`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_SUM_CTOR_FIELD_RECOVERY THEN
    MAP_EVERY EXISTS_TAC[`support:kenv`;`t:kname`;`lps:kname list`;`ni:num`;`s:klevel`;`prop:bool`;`cv:constant_val`;
      `nf:num`;`cvTa:constant_val`;`checked:constant_val#klevel list`;`pvs:kexpr list`;`tail:kexpr`] THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues values rho)))
      (source_drop np(source_readCtorResults np nf tail))=
     MAP(\a. interp S cval env a phi(source_consValues ys(source_consValues values rho)))
      (source_drop np(source_readCtorResults np nf tail))` THEN
    ASM_REWRITE_TAC[SOURCE_DROP_MAP;GSYM MAP_o;o_DEF]]);;
let source_sum_ctor_payload_unique_theorems=[
 "SOURCE_OPEN_READ_CTOR_RESULTS",SOURCE_OPEN_READ_CTOR_RESULTS;
 "SOURCE_SUM_CTOR_PAYLOAD_UNIQUE",SOURCE_SUM_CTOR_PAYLOAD_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SUM CTOR PAYLOAD UNIQUE VERIFIED] %s\n%!" name)source_sum_ctor_payload_unique_theorems;;
