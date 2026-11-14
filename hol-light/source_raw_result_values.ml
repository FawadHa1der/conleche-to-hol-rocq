(* An original raw constructor return depends only on the parameters and
   fields above its base. The generated-prefix tail may therefore vary. *)
open Con_leche;;
open Source_result_parameter_indices;;
open Source_raw_field_base;;
let SOURCE_MK_PIS_RESULT_BOUNDS = prove
 (`!fs body d k. source_fvarRange(source_mkPis fs body)<=d /\ source_bvarBound(source_mkPis fs body)<=k ==>
   source_fvarRange body<=d /\ source_bvarBound body<=k+LENGTH fs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_MK_PIS;LENGTH;ADD_CLAUSES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MK_PIS;SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`body:kexpr`;`d:num`;`SUC k`]) THEN
  ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES]);;
let SOURCE_STRIPPED_RAW_RESULT_BOUNDS = prove
 (`!cty n ps raw nf fs body. source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_stripPis n cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) ==>
   LENGTH ps=n /\ LENGTH fs=nf /\ source_fvarRange body=0 /\ source_bvarBound body<=n+nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  MP_TAC(SPECL[`nf:num`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_mkPis ps(source_mkPis fs body)=cty` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`APPEND(ps:kexpr list)fs`;`body:kexpr`;`0`;`0`]SOURCE_MK_PIS_RESULT_BOUNDS) THEN
  ASM_REWRITE_TAC[SOURCE_MK_PIS_APPEND;LE_0;ADD_CLAUSES;LENGTH_APPEND;LE] THEN ASM_MESON_TAC[]);;
let SOURCE_RAW_RESULT_VALUE_BASE = prove
 (`!e params fields S cval env phi rho rho'. source_fvarRange e=0 /\
   source_bvarBound e<=LENGTH(params:V list)+LENGTH(fields:V list) ==>
   interp S cval env e phi(source_consValues fields(source_consValues params rho))=
   interp S cval env e phi(source_consValues fields(source_consValues params rho'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC INTERP_CLOSED THEN
  EXISTS_TAC `LENGTH(params:V list)+LENGTH(fields:V list)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_BOUND_LEGACY THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`APPEND(params:V list)fields`;`0`;`rho:num->V`;`rho':num->V`]SOURCE_CONS_AGREE_BELOW) THEN
    REWRITE_TAC[LT;ADD_CLAUSES;LENGTH_APPEND;SOURCE_CONS_VALUES_APPEND]]);;
let SOURCE_RAW_RETURN_VALUES_BASE = prove
 (`!e params fields np S cval env phi rho rho'. source_fvarRange e=0 /\
   source_bvarBound e<=LENGTH(params:V list)+LENGTH(fields:V list) ==>
   MAP(\a. interp S cval env a phi(source_consValues fields(source_consValues params rho)))(source_drop np(getAppArgs e))=
   MAP(\a. interp S cval env a phi(source_consValues fields(source_consValues params rho')))(source_drop np(getAppArgs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_RAW_RESULT_VALUE_BASE THEN
  SUBGOAL_THEN `MEM a(getAppArgs e)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_TAKE_DROP;MEM_APPEND];ALL_TAC] THEN
  MP_TAC(SPECL[`e:kexpr`;`0`]SOURCE_APP_ARGS_RANGE) THEN
  MP_TAC(SPECL[`e:kexpr`;`LENGTH(params:V list)+LENGTH(fields:V list)`]SOURCE_APP_ARGS_BVAR_BOUND) THEN
  ASM_REWRITE_TAC[LE_0] THEN ASM_MESON_TAC[ALL_MEM;LE]);;
let source_raw_result_values_theorems=[
 "SOURCE_MK_PIS_RESULT_BOUNDS",SOURCE_MK_PIS_RESULT_BOUNDS;
 "SOURCE_STRIPPED_RAW_RESULT_BOUNDS",SOURCE_STRIPPED_RAW_RESULT_BOUNDS;
 "SOURCE_RAW_RESULT_VALUE_BASE",SOURCE_RAW_RESULT_VALUE_BASE;
 "SOURCE_RAW_RETURN_VALUES_BASE",SOURCE_RAW_RETURN_VALUES_BASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RAW RESULT VALUES VERIFIED] %s\n%!" name)source_raw_result_values_theorems;;
