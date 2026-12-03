(* The restored actual index suffix reads the same hole-independent
   values in the candidate frame as in the true restoration frame. *)
open Con_leche;;
open Source_restored_call_indices;;
open Source_partial_reading;;
open Source_hole_closing;;
open Source_ordinary_result_bounds;;
open Source_generated_closure;;
open Source_former_parameters;;
let SOURCE_RESTORED_NO_OCC_VALUES = prove
 (`!S cval env phi f d dt rho target candidate names lo hi es.
   source_partialImages S cval env phi f d dt rho target /\
   source_agreeOff(source_closedHoles d lo hi)rho candidate /\
   ALL(\e. source_fvarRange e<=d /\ source_bvarBound e=0 /\ ~source_nestOcc names lo hi e)es ==>
   MAP(\e. interp S cval env(source_readAt dt e)phi target)(MAP(source_replaceFVars f)es)=
   MAP(\e. interp S cval env(source_readAt d e)phi candidate)es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM MAP_o;o_DEF] THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_fvarRange e<=d /\ source_bvarBound e=0 /\ ~source_nestOcc names lo hi e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `interp S cval env(source_readAt d e)phi rho` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_PARTIAL_REPLACEMENT_READ_AT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN EXISTS_TAC `source_closedHoles d lo hi` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_READ_NO_HOLES THEN EXISTS_TAC `names:kname list` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_RESTORED_HOLE_INDEX_READING = prove
 (`!S cval env phi f d dt rho target candidate names lo hi leaf i ty name us params.
   source_partialImages S cval env phi f d dt rho target /\
   source_agreeOff(source_closedHoles d lo hi)rho candidate /\
   source_fvarRange leaf<=d /\ source_bvarBound leaf=0 /\
   getAppFn leaf=EFVar i ty /\ f i=SOME(mkAppN(EConst name us)params) /\
   ALL(\e. ~source_nestOcc names lo hi e)(getAppArgs leaf) ==>
   MAP(\e. interp S cval env(source_readAt dt e)phi target)
    (source_drop(LENGTH params)(getAppArgs(source_replaceFVars f leaf)))=
   MAP(\e. interp S cval env(source_readAt d e)phi candidate)(getAppArgs leaf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`leaf:kexpr`;`i:num`;`ty:kexpr`;`f:num->kexpr option`;`name:kname`;`us:klevel list`;`params:kexpr list`]
    SOURCE_RESTORED_HOLE_INDEX_SUFFIX) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_RESTORED_NO_OCC_VALUES THEN
  MAP_EVERY EXISTS_TAC[`rho:num->V`;`names:kname list`;`lo:num`;`hi:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`leaf:kexpr`;`d:num`]SOURCE_APP_ARGS_RANGE) THEN
  MP_TAC(SPEC `leaf:kexpr` SOURCE_APP_ARGS_BVAR_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_MESON_TAC[]);;
let SOURCE_RESTORED_NAMED_INDEX_READING = prove
 (`!S cval env phi f d dt rho target candidate names lo hi leaf name us np.
   source_partialImages S cval env phi f d dt rho target /\
   source_agreeOff(source_closedHoles d lo hi)rho candidate /\
   source_fvarRange leaf<=d /\ source_bvarBound leaf=0 /\ getAppFn leaf=EConst name us /\
   ALL(\e. ~source_nestOcc names lo hi e)(source_drop np(getAppArgs leaf)) ==>
   MAP(\e. interp S cval env(source_readAt dt e)phi target)
    (source_drop np(getAppArgs(source_replaceFVars f leaf)))=
   MAP(\e. interp S cval env(source_readAt d e)phi candidate)(source_drop np(getAppArgs leaf))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`leaf:kexpr`;`name:kname`;`us:klevel list`;`f:num->kexpr option`;`np:num`]
    SOURCE_RESTORED_NAMED_INDEX_SUFFIX) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_RESTORED_NO_OCC_VALUES THEN
  MAP_EVERY EXISTS_TAC[`rho:num->V`;`names:kname list`;`lo:num`;`hi:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`leaf:kexpr`;`d:num`]SOURCE_APP_ARGS_RANGE) THEN
  MP_TAC(SPEC `leaf:kexpr` SOURCE_APP_ARGS_BVAR_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM e(getAppArgs leaf)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TAKE_DROP;MEM_APPEND];ASM_MESON_TAC[ALL_MEM]]);;
let source_leaf_index_reading_theorems=[
 "SOURCE_RESTORED_NO_OCC_VALUES",SOURCE_RESTORED_NO_OCC_VALUES;
 "SOURCE_RESTORED_HOLE_INDEX_READING",SOURCE_RESTORED_HOLE_INDEX_READING;
 "SOURCE_RESTORED_NAMED_INDEX_READING",SOURCE_RESTORED_NAMED_INDEX_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE LEAF INDEX READING VERIFIED] %s\n%!" name)source_leaf_index_reading_theorems;;
