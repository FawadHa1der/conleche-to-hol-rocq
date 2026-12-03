(* Checked projection guards select exactly the proof-point fields needed
   by the generated body, using actual opened constructor witnesses. *)
open Con_leche;;
open Source_nest_context;;
open Source_block_telescope;;
open Source_block_constructors;;
open Source_projection_opened_field;;
open Source_projection_guard_levels;;
let SOURCE_PROJECTION_OPENED_ZERO_SORT = prove
 (`!S cval env phi r n prop large s d e fvs body idxs sorts rho xs j.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs /\
   source_checkStructFieldSortsI r env prop large s d fvs idxs n=INR sorts /\
   j<n /\ Level_eval phi(source_getDefault sorts j LZero)=0 ==> EL j xs=st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=n /\ LENGTH(sorts:klevel list)=n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ASM_MESON_TAC[SOURCE_FIELD_SORTS_LENGTH]];ALL_TAC] THEN
  SUBGOAL_THEN `Level_eval phi(EL j(sorts:klevel list))=0` ASSUME_TAC THENL
   [UNDISCH_TAC `Level_eval phi(source_getDefault sorts j LZero)=0` THEN
    ASM_REWRITE_TAC[SOURCE_GET_DEFAULT];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `n:num`;`prop:bool`;`large:bool`;`s:klevel`;`d:num`;`e:kexpr`;`fvs:kexpr list`;`body:kexpr`;
    `idxs:kexpr list`;`sorts:klevel list`;`rho:num->V`;`xs:V list`;`j:num`;`EL j(fvs:kexpr list)`]
    SOURCE_PROJECTION_OPENED_FIELD_POINT) THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN]);;
let SOURCE_PROP_PROJECTION_OPENED_POINTS = prove
 (`!S cval env phi r entry us n large s d e fvs body idxs sorts rho xs cty i.
   SetTheory S /\ source_callsSound S cval env(Level_substFn phi(source_pe_levelparams entry)us)r /\
   source_framedTypeAt S cval env(Level_substFn phi(source_pe_levelparams entry)us)rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_spineFit S cval env(Level_substFn phi(source_pe_levelparams entry)us)rho
     (source_readFields d(MAP source_fvarTypeD fvs))xs /\
   source_checkStructFieldSortsI r env T large s d fvs idxs n=INR sorts /\
   i<n /\ source_pe_fieldsort entry=source_getDefault(source_structProjGuards cty d n sorts)i LZero /\
   uc_equiv(source_pe_structsort entry)LZero=SOME T /\ source_entryFireOk entry us ==>
   EL i xs=st_pt S /\ (!j. j<i /\ source_structUsedLater cty d j ==> EL j xs=st_pt S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`entry:proj_entry`;`cty:kexpr`;`d:num`;`n:num`;`sorts:klevel list`;`i:num`;
    `us:klevel list`;`phi:kname->num`]SOURCE_PROP_PROJECTION_GUARD_INST_ZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j<n /\ Level_eval(Level_substFn phi(source_pe_levelparams entry)us)
    (source_getDefault sorts j LZero)=0 ==> EL j(xs:V list)=st_pt S` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
      `Level_substFn phi(source_pe_levelparams entry)us`;`r:source_calls`;`n:num`;`T`;`large:bool`;
      `s:klevel`;`d:num`;`e:kexpr`;`fvs:kexpr list`;`body:kexpr`;`idxs:kexpr list`;`sorts:klevel list`;
      `rho:num->V`;`xs:V list`;`j:num`]SOURCE_PROJECTION_OPENED_ZERO_SORT) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LT_TRANS]]);;
let SOURCE_NONPROP_PROJECTION_OPENED_POINTS = prove
 (`!S cval env phi r n large s d e fvs body idxs sorts rho xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs /\
   source_checkStructFieldSortsI r env F large s d fvs idxs n=INR sorts /\ Level_eval phi s=0 ==>
   !j. j<n ==> EL j xs=st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `n:num`;`large:bool`;`s:klevel`;`d:num`;`e:kexpr`;`fvs:kexpr list`;`body:kexpr`;
    `idxs:kexpr list`;`sorts:klevel list`;`rho:num->V`;`xs:V list`;`j:num`;`EL j(fvs:kexpr list)`]
    SOURCE_PROJECTION_OPENED_NONPROP_POINT) THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN]);;
let source_projection_erased_fields_theorems=[
 "SOURCE_PROJECTION_OPENED_ZERO_SORT",SOURCE_PROJECTION_OPENED_ZERO_SORT;
 "SOURCE_PROP_PROJECTION_OPENED_POINTS",SOURCE_PROP_PROJECTION_OPENED_POINTS;
 "SOURCE_NONPROP_PROJECTION_OPENED_POINTS",SOURCE_NONPROP_PROJECTION_OPENED_POINTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION ERASED FIELDS VERIFIED] %s\n%!" name)source_projection_erased_fields_theorems;;
