(* A frame's actual instance checks and executed crest inference supply
   graded constructor types in the concrete enclosing variable context. *)
open Con_leche;;
open Source_positivity_stack_bindings;;
open Source_group_crest_bindings;;
open Source_variable_type_context;;
open Source_type_context;;
open Source_container_hole_frames;;
let SOURCE_POS_INSTANCE_CHECKED_CREST = prove
 (`!S cval env phi r ctx prog vars us ds grp cty crest ty u rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH vars=source_hiAt ctx(LENGTH prog) /\ source_boundVariables vars /\
   ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)ds /\
   source_posGroupInstances ctx prog us ds grp /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(LENGTH vars+i)(SND p))grp)cty=SOME crest /\
   GSat S cval env(source_variableContext(APPEND vars(source_mapIdx(\i p. EFVar(LENGTH vars+i)(SND p))grp)))phi rho /\
   source_call_infer r env(LENGTH vars+LENGTH grp)crest=INR ty /\
   source_ensureSort r env(LENGTH vars+LENGTH grp)ty=INR u ==>
   source_variableTypeAt S cval env phi rho
    (APPEND vars(source_mapIdx(\i p. EFVar(LENGTH vars+i)(SND p))grp))crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\p:kname#kexpr. source_frame(LENGTH(vars:kexpr list))(SND p) /\
    source_knownVariables vars(SND p))grp` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_GROUP_INSTANCE_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`env:kenv`;`us:klevel list`;`ds:kexpr list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(LENGTH(vars:kexpr list)+LENGTH(grp:(kname#kexpr)list))crest`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GROUP_CHECKED_CREST_TYPE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ds:kexpr list`;`us:klevel list`;`cty:kexpr`;`ty:kexpr`;`u:klevel`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(APPEND vars(source_mapIdx(\i p:kname#kexpr. EFVar(LENGTH(vars:kexpr list)+i)(SND p))grp))`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ENUMERATED_GROUP_HOLES_BOUND];ALL_TAC] THEN
  SUBGOAL_THEN `source_knownVariables(APPEND vars(source_mapIdx(\i p:kname#kexpr. EFVar(LENGTH(vars:kexpr list)+i)(SND p))grp))crest`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_GROUP_CREST_BINDINGS];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `LENGTH(vars:kexpr list)=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`]) THEN
  ASM_REWRITE_TAC[SOURCE_VARIABLE_TYPE_AT;LENGTH_APPEND;SOURCE_MAP_IDX_LENGTH;
   ASSUME `LENGTH(vars:kexpr list)=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
  ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE]);;
let source_positivity_checked_frame_crest_theorems=["SOURCE_POS_INSTANCE_CHECKED_CREST",SOURCE_POS_INSTANCE_CHECKED_CREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CHECKED FRAME CREST VERIFIED] %s\n%!" name)source_positivity_checked_frame_crest_theorems;;
