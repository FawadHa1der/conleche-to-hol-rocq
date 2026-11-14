(* Parameter specialization preserves each original return-index value.
   This compares lists of readings, rather than trying to invert a type value. *)
open Con_leche;;
open Source_result_parameter_values;;
open Source_result_parameter_syntax;;
open Source_ordinary_result_bounds;;
open Source_open_field_reading_bounds;;
let SOURCE_APP_ARGS_BVAR_BOUND = prove
 (`!e n. source_bvarBound e<=n ==> ALL(\a. source_bvarBound a<=n)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_BVARBOUND;getAppArgs;ALL;ALL_APPEND;UC_MAX_LE] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_SPECIALIZED_RESULT_INDICES = prove
 (`!args e np name us d S cval env phi rho xs.
   getAppFn e=EConst name us /\ source_fvarRange e<=d /\ source_bvarBound e<=LENGTH args+LENGTH xs /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args ==>
   MAP(\a. interp S cval env(source_closeN d(LENGTH xs)a)phi(source_consValues xs rho))
     (source_drop np(getAppArgs(source_specializeResult args(LENGTH xs)e)))=
   MAP(\a. interp S cval env(source_closeN d(LENGTH args+LENGTH xs)a)phi
     (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)))
     (source_drop np(getAppArgs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`e:kexpr`;`LENGTH(xs:V list)`;`name:kname`;`us:klevel list`]
   SOURCE_SPECIALIZED_CONSTANT_HEAD_ARGS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_DROP_MAP;GSYM MAP_o;o_DEF] THEN
  MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_SPECIALIZED_RESULT_VALUE THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MEM a(getAppArgs e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TAKE_DROP;MEM_APPEND];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_APP_ARGS_RANGE;SOURCE_APP_ARGS_BVAR_BOUND;ALL_MEM]);;
let SOURCE_SPECIALIZED_CTOR_INDEX_VALUES = prove
 (`!args ps fs body tail np name us d S cval env phi rho xs.
   LENGTH ps=LENGTH args /\ source_instPisWith args(source_mkPis ps(source_mkPis fs body))=SOME tail /\
   getAppFn body=EConst name us /\ LENGTH(xs:V list)=LENGTH fs /\
   source_fvarRange body<=d /\ source_bvarBound body<=LENGTH args+LENGTH fs /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args ==>
   MAP(\a. interp S cval env a phi(source_consValues xs rho))(source_drop np(source_readCtorResults d(LENGTH fs)tail))=
   MAP(\a. interp S cval env(source_closeN d(LENGTH args+LENGTH fs)a)phi
     (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)))
     (source_drop np(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`tail:kexpr`;`d:num`]
   SOURCE_SPECIALIZED_CTOR_RESULTS) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SOURCE_DROP_MAP;GSYM MAP_o;o_DEF] THEN
  MP_TAC(SPECL[`args:kexpr list`;`body:kexpr`;`np:num`;`name:kname`;`us:klevel list`;`d:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]
   SOURCE_SPECIALIZED_RESULT_INDICES) THEN ASM_REWRITE_TAC[]);;
let SOURCE_OPENED_CTOR_RESULTS_BOUNDS = prove
 (`!n e d fvs body. source_fvarRange e<=d /\ source_bvarBound e=0 /\ source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_readCtorResults d n e=MAP(source_readAt(d+n))(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`n:num`;`e:kexpr`;`source_readFields d(MAP source_fvarTypeD fvs)`;
   `source_readAt(d+n)body`]SOURCE_READ_CTOR_EXACT) THEN
  ASM_SIMP_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_OPEN_FIELDS_READING_BOUNDS;SOURCE_READ_APP_ARGS] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];MESON_TAC[]]);;
let source_result_parameter_indices_theorems=[
 "SOURCE_APP_ARGS_BVAR_BOUND",SOURCE_APP_ARGS_BVAR_BOUND;
 "SOURCE_SPECIALIZED_RESULT_INDICES",SOURCE_SPECIALIZED_RESULT_INDICES;
 "SOURCE_SPECIALIZED_CTOR_INDEX_VALUES",SOURCE_SPECIALIZED_CTOR_INDEX_VALUES;
 "SOURCE_OPENED_CTOR_RESULTS_BOUNDS",SOURCE_OPENED_CTOR_RESULTS_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESULT PARAMETER INDICES VERIFIED] %s\n%!" name)source_result_parameter_indices_theorems;;
