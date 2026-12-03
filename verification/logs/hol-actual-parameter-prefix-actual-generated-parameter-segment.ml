(* Fitting the executed generated prefix fits its actual parameter segment.
   Both semantic values and the residual frame are computed from that prefix. *)
open Con_leche;;
open Source_block_constructors;;
open Source_former_parameters;;
open Source_graph_recursor_value;;
open Source_hole_spines;;
open Source_hole_telescope;;
open Source_member_holes;;
open Source_generation_ready;;
open Source_prefix_entries;;
open Source_rule_prefix_fit;;
open Source_bound_prefix_values;;
open Source_recursive_frame_shift;;
let SOURCE_ACTUAL_PARAMETER_PREFIX_FIT = prove
 (`!S cval env phi rho g vars prefix.
   source_generationReady g /\ source_genParams g=vars /\ source_boundVariables vars /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix ==>
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\
   LENGTH(source_genPrefix g)=LENGTH vars+LENGTH(source_genSlots g) /\
   MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi(source_consValues prefix rho))vars=
    source_take(LENGTH vars)prefix /\
   source_spineFit S cval env phi rho(source_readFields 0(MAP source_fvarTypeD vars))
    (source_take(LENGTH vars)prefix) /\
   source_dropFrame(LENGTH(source_genSlots g))(source_consValues prefix rho)=
    source_consValues(source_take(LENGTH vars)prefix)rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_prefixBinders g=SOME(source_genPrefix g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GENERATION_READY];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)` ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SOURCE_SPINE_FIT_LENGTH
     (ASSUME `source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix`)) THEN
    REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_genPrefix g)=LENGTH(vars:kexpr list)+LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PREFIX_BINDERS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(vars:kexpr list)<=LENGTH(prefix:V list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_ADD];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_take(LENGTH(vars:kexpr list))(prefix:V list))=LENGTH vars` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_drop(LENGTH(vars:kexpr list))(prefix:V list))=LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_DROP_LENGTH;ADD_SUB2];ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[GSYM(ASSUME `LENGTH(prefix:V list)=LENGTH(source_genPrefix g)`)] THEN
    MP_TAC(SPECL[`vars:kexpr list`;`prefix:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`rho:num->V`;`LENGTH(vars:kexpr list)`]SOURCE_BOUND_PREFIX_VALUES) THEN
    ASM_REWRITE_TAC[LE_REFL;REWRITE_RULE[APPEND_NIL]
     (ISPECL[`vars:kexpr list`;`[]:kexpr list`]SOURCE_TAKE_APPEND_PREFIX)];
    MP_TAC(REWRITE_RULE[SOURCE_PREFIX_BINDERS_RUN](ASSUME `source_prefixBinders g=SOME(source_genPrefix g)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `bs:kexpr list` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL[`MAP source_fvarTypeD(vars:kexpr list)`;`bs:kexpr list`;`S:st_ops`;
     `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
     `source_take(LENGTH(vars:kexpr list))(prefix:V list)`;`source_drop(LENGTH(vars:kexpr list))(prefix:V list)`]
     SOURCE_RULE_PREFIX_FIT) THEN
    ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_TAKE_DROP] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`source_drop(LENGTH(vars:kexpr list))(prefix:V list)`;
     `source_consValues(source_take(LENGTH(vars:kexpr list))(prefix:V list))rho`]SOURCE_DROP_FRAME_CONS) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_CONS_VALUES_APPEND;SOURCE_TAKE_DROP]]);;
let source_fitted_actual_parameter_prefix_theorems=[
 "SOURCE_ACTUAL_PARAMETER_PREFIX_FIT",SOURCE_ACTUAL_PARAMETER_PREFIX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED ACTUAL PARAMETER PREFIX VERIFIED] %s\n%!" name)source_fitted_actual_parameter_prefix_theorems;;
