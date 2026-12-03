(* Restored source leaves retain the exact call-index suffix. Hole images
   contribute only the stored parameter prefix, which is removed here. *)
open Con_leche;;
open Source_erased_return_shape;;
open Source_graph_recursor_value;;
open Source_crest_type_reading;;
open Source_hole_restored_arity;;
let SOURCE_RESTORED_CALL_INDEX_SUFFIX = prove
 (`!w name us params indices.
   source_eraseFVarTys w=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) ==>
   MAP source_eraseFVarTys(source_drop(LENGTH params)(getAppArgs w))=MAP source_eraseFVarTys indices`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(AP_TERM `\e:kexpr. source_drop(LENGTH(params:kexpr list))(getAppArgs e)`
    (ASSUME `source_eraseFVarTys w=mkAppN(EConst name us)(APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices))`)) THEN
  REWRITE_TAC[SOURCE_ERASE_APP_ARGS;SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;SOURCE_DROP_MAP] THEN
  SUBGOAL_THEN `source_drop(LENGTH(params:kexpr list))
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices))=MAP source_eraseFVarTys indices` SUBST1_TAC THENL
   [MP_TAC(ISPECL[`MAP source_eraseFVarTys params`;`MAP source_eraseFVarTys indices`]SOURCE_DROP_APPEND_PREFIX) THEN
    REWRITE_TAC[LENGTH_MAP];REWRITE_TAC[]]);;
let SOURCE_RESTORED_CALL_INDEX_VALUES = prove
 (`!S cval env phi rho d w name us params indices.
   source_eraseFVarTys w=mkAppN(EConst name us)
    (APPEND(MAP source_eraseFVarTys params)(MAP source_eraseFVarTys indices)) ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop(LENGTH params)(getAppArgs w))=
   MAP(\a. interp S cval env(source_readAt d a)phi rho)indices`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`w:kexpr`;`name:kname`;`us:klevel list`;`params:kexpr list`;`indices:kexpr list`]
    SOURCE_RESTORED_CALL_INDEX_SUFFIX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `MAP(\a:kexpr. interp S cval env(source_readAt d a)phi rho)`) THEN
  REWRITE_TAC[GSYM MAP_o;o_DEF;SOURCE_READ_ERASURE]);;
let SOURCE_RESTORED_HOLE_INDEX_SUFFIX = prove
 (`!leaf i ty f name us params.
   getAppFn leaf=EFVar i ty /\ f i=SOME(mkAppN(EConst name us)params) ==>
   source_drop(LENGTH params)(getAppArgs(source_replaceFVars f leaf))=
    MAP(source_replaceFVars f)(getAppArgs leaf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC(LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
  ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS;SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;
    SOURCE_DROP_APPEND_PREFIX]);;
let SOURCE_RESTORED_NAMED_INDEX_SUFFIX = prove
 (`!leaf name us f np. getAppFn leaf=EConst name us ==>
   source_drop np(getAppArgs(source_replaceFVars f leaf))=
    MAP(source_replaceFVars f)(source_drop np(getAppArgs leaf))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC(LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
  ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS;SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;SOURCE_DROP_MAP]);;
let source_restored_call_indices_theorems=[
 "SOURCE_RESTORED_CALL_INDEX_SUFFIX",SOURCE_RESTORED_CALL_INDEX_SUFFIX;
 "SOURCE_RESTORED_CALL_INDEX_VALUES",SOURCE_RESTORED_CALL_INDEX_VALUES;
 "SOURCE_RESTORED_HOLE_INDEX_SUFFIX",SOURCE_RESTORED_HOLE_INDEX_SUFFIX;
 "SOURCE_RESTORED_NAMED_INDEX_SUFFIX",SOURCE_RESTORED_NAMED_INDEX_SUFFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESTORED CALL INDICES VERIFIED] %s\n%!" name)source_restored_call_indices_theorems;;
