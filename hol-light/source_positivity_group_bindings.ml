(* Every constructor of an executed group has a closed stored signature.
   Its actual crest therefore lives in the canonical extended stack. *)
open Con_leche;;
open Source_positivity_stack_bindings;;
open Source_positivity_stack_variables;;
open Source_container_lookup_scope;;
open Source_group_crest_bindings;;
open Source_projection_run;;
let SOURCE_POS_GROUP_CREST_BINDINGS = prove
 (`!ctx prog base env us ds grp cs cv nf crest.
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   source_boundVariables(source_posStackVariables ctx prog base) /\
   ALL(\a. source_frame(source_hiAt ctx(LENGTH prog))a /\
     source_knownVariables(source_posStackVariables ctx prog base)a)ds /\
   source_posGroupInstances ctx prog us ds grp /\
   source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs /\ MEM(cv,nf)cs /\
   source_nestCrest(MAP FST grp)us ds
    (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)
    (source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
   source_frame(source_hiAt ctx(LENGTH prog)+LENGTH grp)crest /\
   source_knownVariables(source_posStackVariables ctx(source_posGroupStack ctx prog us ds grp)base)crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_posStackVariables ctx prog base)=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`MAP FST(grp:(kname#kexpr)list)`;`ctx:source_nest_ctx`;`env:kenv`;
      `LENGTH(ds:kexpr list)`;`cs:(constant_val#num)list`]SOURCE_NEST_GROUP_TYPES_SCOPED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_fvarRange(cv_type(FST(cv:constant_val,nf:num)))=0 /\
      source_bvarBound(cv_type(FST(cv,nf)))=0` MP_TAC THENL [ASM_MESON_TAC[ALL_MEM];REWRITE_TAC[FST]];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\p:kname#kexpr. source_frame(LENGTH(source_posStackVariables ctx prog base))(SND p) /\
    source_knownVariables(source_posStackVariables ctx prog base)(SND p))grp` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_GROUP_INSTANCE_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`env:kenv`;`us:klevel list`;`ds:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`source_posStackVariables ctx prog base`;`grp:(kname#kexpr)list`;`ds:kexpr list`;`us:klevel list`;
    `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`]SOURCE_GROUP_CREST_BINDINGS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_GROUP]);;
let source_positivity_group_bindings_theorems=["SOURCE_POS_GROUP_CREST_BINDINGS",SOURCE_POS_GROUP_CREST_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP BINDINGS VERIFIED] %s\n%!" name)source_positivity_group_bindings_theorems;;
