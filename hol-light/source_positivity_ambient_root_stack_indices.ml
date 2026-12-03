(* A root hole inherited by a nested caller is typed by its actual stored
   annotation and context. The original caller parameter vector is derived
   from readback agreement before the graded leaf yields its frozen fit. *)
open Con_leche;;
open Source_root_declared_telescope;;
open Source_root_instantiated_hole_head;;
open Source_positivity_root_stack_binding;;
open Source_positivity_root_parameter_values;;
open Source_positivity_graded_root_indices;;
open Source_graded_hole_index_fit;;
open Source_positivity_owner_typed_indices;;
open Source_positivity_stack_variables;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_stored_group_selection;;
open Source_type_context;;
open Source_hole_values;;
open Source_nest_records;;
let SOURCE_POS_AMBIENT_GRADED_ROOT_STACK_INDICES = prove
 (`!S D env cval phi rootPhi ctx prog holes m name cv caps sigma dt target initial initialBase xs candidate depth slot
   stack roots leaf leafTy us holeBase values.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ MEM name(source_lfpNames D) /\ m=source_lfpMember D name /\
   source_lfpFormerEntry D env m name cv caps /\ cv_lparams cv=source_lfpLparams D /\
   rootPhi=Level_substFn phi(source_lfpLparams D)(MAP LParam(source_lfpLparams D)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ source_nestHoles ctx=SOME holes /\
   LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\ LENGTH(source_ctxParams ctx)=LENGTH(source_lfpParams D) /\
   LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\
   source_nthOption(source_ctxNames ctx)m=SOME name /\ slot=source_ctxNumParams ctx+m /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   source_boundVariables(source_posStackVariables ctx prog(APPEND(source_ctxParams ctx)holes)) /\
   ALL(\a. source_fvarRange a<=source_hiAt ctx(LENGTH(prog:source_nest_hole list)) /\ source_bvarBound a=0)(source_ctxParams ctx) /\
   GSat S cval env(source_variableContext(source_posStackVariables ctx prog(APPEND(source_ctxParams ctx)holes)))phi sigma /\
   source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list))))
     sigma(source_posReadback S cval env phi ctx prog dt target) /\
   initial=source_consValues(MAP(\a. interp S cval env(source_readAt dt a)phi target)(source_ctxParams ctx))initialBase /\
   depth=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH xs /\ candidate=source_consValues xs sigma /\
   source_nestHoleAt ctx stack slot=SOME(SourceNestHole(SourceNestKey name us(source_ctxParams ctx))holeBase) /\
   getAppFn leaf=EFVar slot leafTy /\ source_posFieldLeaf ctx stack leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH stack))leaf /\
   source_framedTypeAt S cval env phi candidate depth leaf /\
   values=MAP(\a. interp S cval env(source_readAt depth a)phi candidate)(getAppArgs leaf) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)rootPhi initial(source_lfpIndices D m)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpFormerSyntax D env` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_lfpFormerRecord S D env cval`) THEN REWRITE_TAC[SOURCE_LFP_FORMER_RECORD] THEN MESON_TAC[];ALL_TAC] THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_LFP_FORMER_ENTRY](ASSUME `source_lfpFormerEntry D env m name cv caps`))) THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`;`holes:kexpr list`;`prog:source_nest_hole list`;
   `m:num`;`name:kname`;`cv:constant_val`;`caps:ind_caps`]SOURCE_POS_ROOT_STACK_BINDING) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[GSYM(ASSUME `slot=source_ctxNumParams ctx+m`)] THEN DISCH_THEN(X_CHOOSE_THEN `ann:kexpr` STRIP_ASSUME_TAC)] THEN
  MP_TAC(source_owner_typed_spec SOURCE_ROOT_INSTANCE_HEAD_MEMBER
   ["args",`source_ctxParams ctx`;"ty",`ann:kexpr`;"vars",`source_posStackVariables ctx prog(APPEND(source_ctxParams ctx)holes)`;
    "d",`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;"base",`initialBase:num->V`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   MATCH_MP_TAC SOURCE_POS_STACK_VARIABLES_LENGTH THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
   `prog:source_nest_hole list`;`holes:kexpr list`;`dt:num`;`target:num->V`;`sigma:num->V`]SOURCE_POS_ROOT_PARAMETER_VALUES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `st_mem S(candidate(depth-1-slot))
    (interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))phi initial)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `initial=source_consValues(MAP(\a. interp S cval env(source_readAt dt a)phi target)(source_ctxParams ctx))initialBase`;
     GSYM(ASSUME `MAP(\a. interp S cval env(source_readAt(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))a)phi sigma)(source_ctxParams ctx)=
      MAP(\a. interp S cval env(source_readAt dt a)phi target)(source_ctxParams ctx)`)] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S(candidate(depth-1-slot))
    (interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))rootPhi initial)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`source_lfpFrozenValues D`;`source_lfpFrozenEnv D`;
      `m:num`;`name:kname`;`cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`rootPhi:kname->num`;`initial:num->V`]
      SOURCE_ROOT_DECLARED_TELESCOPE_READING) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC th) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`stack:source_nest_hole list`;`leaf:kexpr`;`roots:source_pos_tree list`;`slot:num`;
   `leafTy:kexpr`;`SourceNestHole(SourceNestKey name us(source_ctxParams ctx))holeBase`]SOURCE_POS_HOLE_LEAF_ARITY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_KEYARGS] THEN DISCH_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;`name:kname`]SOURCE_LFP_MEMBER_ARITY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `LENGTH(values:V list)=LENGTH(source_lfpIndices D m)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `values=MAP(\a. interp S cval env(source_readAt depth a)phi candidate)(getAppArgs leaf)`;LENGTH_MAP;
     ASSUME `m=source_lfpMember D name`] THEN
    MP_TAC(ASSUME `LENGTH(getAppArgs leaf)+LENGTH(source_ctxParams ctx)=source_nestArity ctx name`) THEN
    REWRITE_TAC[ASSUME `LENGTH(source_ctxParams ctx)=LENGTH(source_lfpParams D)`;
     ASSUME `source_nestArity ctx name=LENGTH(source_lfpParams D)+LENGTH(source_lfpIndices D(source_lfpMember D name))`] THEN
    MESON_TAC[ADD_SYM;EQ_ADD_RCANCEL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`candidate:num->V`;
   `depth:num`;`leaf:kexpr`]SOURCE_FRAMED_TYPE_AT_GRADE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MATCH_MP_TAC SOURCE_GRADED_HOLE_TELESCOPE_FIT THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`depth:num`;`leaf:kexpr`;
   `slot:num`;`leafTy:kexpr`;`candidate:num->V`;
   `\rho:num->V. interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(ESort(source_formerSort cv))rootPhi rho`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[SOURCE_PI_FIELDS_READING] THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_ambient_root_stack_indices_theorems=["SOURCE_POS_AMBIENT_GRADED_ROOT_STACK_INDICES",SOURCE_POS_AMBIENT_GRADED_ROOT_STACK_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT ROOT STACK INDICES VERIFIED] %s\n%!" name)source_positivity_ambient_root_stack_indices_theorems;;
