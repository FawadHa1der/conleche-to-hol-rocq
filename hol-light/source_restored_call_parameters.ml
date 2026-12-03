(* The same exact erased call shape that fixes recursive indices also
   fixes its named head and parameter prefix at the true restoration frame. *)
open Con_leche;;
open Source_restored_call_indices;;
open Source_erased_return_shape;;
open Source_graph_recursor_value;;
open Source_crest_type_reading;;
open Source_partial_reading;;
open Source_ordinary_result_bounds;;
open Source_generated_closure;;
open Source_canonical_return_head;;
open Source_hole_restored_arity;;
let SOURCE_RESTORED_CALL_PARAMETER_PREFIX = prove
 (`!w name us params indices.
   source_eraseFVarTys w=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) ==>
   MAP source_eraseFVarTys(source_take(LENGTH params)(getAppArgs w))=MAP source_eraseFVarTys params`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(AP_TERM `\e:kexpr. source_take(LENGTH(params:kexpr list))(getAppArgs e)`
    (ASSUME `source_eraseFVarTys w=mkAppN(EConst name us)(APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices))`)) THEN
  REWRITE_TAC[SOURCE_ERASE_APP_ARGS;SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;SOURCE_TAKE_MAP] THEN
  SUBGOAL_THEN `source_take(LENGTH(params:kexpr list))
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices))=MAP source_eraseFVarTys params` SUBST1_TAC THENL
   [MP_TAC(ISPECL[`MAP source_eraseFVarTys params`;`MAP source_eraseFVarTys indices`]SOURCE_TAKE_APPEND_PREFIX) THEN
    REWRITE_TAC[LENGTH_MAP];REWRITE_TAC[]]);;
let SOURCE_RESTORED_CALL_PARAMETER_VALUES = prove
 (`!S cval env phi rho d w name us params indices.
   source_eraseFVarTys w=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take(LENGTH params)(getAppArgs w))=
   MAP(\a. interp S cval env(source_readAt d a)phi rho)params`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`w:kexpr`;`name:kname`;`us:klevel list`;`params:kexpr list`;`indices:kexpr list`]
    SOURCE_RESTORED_CALL_PARAMETER_PREFIX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `MAP(\a:kexpr. interp S cval env(source_readAt d a)phi rho)`) THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_READ_ERASURE]);;
let SOURCE_RESTORED_NAMED_CALL_PARAMETERS = prove
 (`!S cval env phi f d dt rho target leaf leafName leafLevels name us params indices.
   source_partialImages S cval env phi f d dt rho target /\
   source_fvarRange leaf<=d /\ source_bvarBound leaf=0 /\ getAppFn leaf=EConst leafName leafLevels /\
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) ==>
   leafName=name /\ leafLevels=us /\
   MAP(\a. interp S cval env(source_readAt dt a)phi target)params=
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take(LENGTH params)(getAppArgs leaf))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_replaceFVars f leaf=mkAppN(EConst leafName leafLevels)(MAP(source_replaceFVars f)(getAppArgs leaf))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS];ALL_TAC] THEN
  SUBGOAL_THEN `(leafName:kname)=name /\ (leafLevels:klevel list)=us` STRIP_ASSUME_TAC THENL
   [MP_TAC(AP_TERM `getAppFn`
     (ASSUME `source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)(APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices))`)) THEN
    ASM_REWRITE_TAC[SOURCE_ERASE_APP_HEAD;SOURCE_MKAPPN_HEAD;getAppFn;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;injectivity "kexpr"];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`target:num->V`;`dt:num`;
   `source_replaceFVars f leaf`;`name:kname`;`us:klevel list`;`params:kexpr list`;`indices:kexpr list`]
   SOURCE_RESTORED_CALL_PARAMETER_VALUES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV[GSYM th])] THEN
  ASM_REWRITE_TAC[SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;SOURCE_TAKE_MAP;GSYM MAP_o;o_DEF] THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `MEM a(getAppArgs leaf)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TAKE_DROP;MEM_APPEND];ALL_TAC] THEN
  MP_TAC(SPECL[`leaf:kexpr`;`d:num`]SOURCE_APP_ARGS_RANGE) THEN
  MP_TAC(SPEC `leaf:kexpr`SOURCE_APP_ARGS_BVAR_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_PARTIAL_REPLACEMENT_READ_AT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_RESTORED_HOLE_CALL_PARAMETERS = prove
 (`!S cval env phi target dt f leaf slot ty holeName holeLevels saved name us params indices.
   getAppFn leaf=EFVar slot ty /\ f slot=SOME(mkAppN(EConst holeName holeLevels)saved) /\
   LENGTH saved=LENGTH params /\
   source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) ==>
   holeName=name /\ holeLevels=us /\
   MAP(\a. interp S cval env(source_readAt dt a)phi target)saved=
   MAP(\a. interp S cval env(source_readAt dt a)phi target)params`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_replaceFVars f leaf=mkAppN(EConst holeName holeLevels)
    (APPEND saved(MAP(source_replaceFVars f)(getAppArgs leaf)))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS;MKAPPN_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `(holeName:kname)=name /\ (holeLevels:klevel list)=us` STRIP_ASSUME_TAC THENL
   [MP_TAC(AP_TERM `getAppFn`
     (ASSUME `source_eraseFVarTys(source_replaceFVars f leaf)=mkAppN(EConst name us)(APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices))`)) THEN
    ASM_REWRITE_TAC[SOURCE_ERASE_APP_HEAD;SOURCE_MKAPPN_HEAD;getAppFn;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS;injectivity "kexpr"];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`target:num->V`;`dt:num`;
   `source_replaceFVars f leaf`;`name:kname`;`us:klevel list`;`params:kexpr list`;`indices:kexpr list`]
   SOURCE_RESTORED_CALL_PARAMETER_VALUES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ASSUME `source_replaceFVars f leaf=mkAppN(EConst holeName holeLevels)
    (APPEND saved(MAP(source_replaceFVars f)(getAppArgs leaf)))`;
    SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;GSYM(ASSUME `LENGTH(saved:kexpr list)=LENGTH(params:kexpr list)`);
    SOURCE_TAKE_APPEND_PREFIX]);;
let source_restored_call_parameters_theorems=[
 "SOURCE_RESTORED_CALL_PARAMETER_PREFIX",SOURCE_RESTORED_CALL_PARAMETER_PREFIX;
 "SOURCE_RESTORED_CALL_PARAMETER_VALUES",SOURCE_RESTORED_CALL_PARAMETER_VALUES;
 "SOURCE_RESTORED_NAMED_CALL_PARAMETERS",SOURCE_RESTORED_NAMED_CALL_PARAMETERS;
 "SOURCE_RESTORED_HOLE_CALL_PARAMETERS",SOURCE_RESTORED_HOLE_CALL_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED CALL PARAMETERS VERIFIED] %s\n%!" name)source_restored_call_parameters_theorems;;
