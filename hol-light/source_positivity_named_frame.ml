(* An executed named field uses the monotone frame at its retained key.
   Common parameter typing is recovered from the actual annotated context;
   only the source-guarded indices are held constant. *)
open Con_leche;;
open Source_positivity_frame_monotone;;
open Source_positivity_named_carrier_mono;;
open Source_parameter_key_context;;
open Source_stored_key_pointfree;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
open Source_positivity_monotone_context;;
open Source_positivity_monotone_drop;;
open Source_nested_variable_types;;
open Source_nat_reduction;;
open Source_hole_closing;;
let SOURCE_POS_NAMED_FRAME_MONO = prove
 (`!S D env cval phi ctx prog anc m n cv caps us ds indices hi k ni ty grp rel.
   SetTheory S /\ EnvModel_pred S env cval /\ source_ctxFind ctx=Env_find env /\
   source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\
   source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH ds=LENGTH(source_lfpParams D) /\ LENGTH indices=ni /\
   (!c. MEM c(MAP FST(grp:(kname#kexpr)list)) <=> MEM c(source_lfpNames D)) /\
   ALL(source_frame hi)ds /\ hi=source_hiAt ctx(LENGTH anc) /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_frame(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) /\
   source_nestedVariableTypes S cval env phi rel(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)indices /\
   source_posMonoContext S ctx prog(hi+k)rel /\
   source_posMonoContext S ctx anc hi(source_dropRel k rel) /\
   source_posFrameMono S cval env phi ctx anc us ds grp ==>
   source_monoOn S cval env phi rel(source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_lparams cv=source_lfpLparams D` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_LEVEL_PARAMS_LOOKUP THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`m:num`;`n:kname`;`caps:ind_caps`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`ni:num`;`ty:kexpr`]SOURCE_LFP_KEY_INSTANCE_METADATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpKeyContext S D env cval phi us ds hi(source_dropRel k rel)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_TYPED_KEY_CONTEXT THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`m:num`;`n:kname`;`indices:kexpr list`;`ni:num`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constOn S cval env phi rel)(MAP(source_readAt(hi+k))indices)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ALL(source_frame(hi+k))(indices:kexpr list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;ALL_APPEND];ALL_TAC] THEN
    REWRITE_TAC[ALL_MAP;o_DEF;GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_READ_CONSTANT_OFF_HOLES THEN
    MAP_EVERY EXISTS_TAC[`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE;SOURCE_POS_MONO_CONTEXT];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(cv_lparams cv) /\ LENGTH(indices:kexpr list)=LENGTH(source_lfpIndices D m)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  GEN_REWRITE_TAC DEPTH_CONV[GSYM(ASSUME `hi=source_hiAt ctx(LENGTH(anc:source_nest_hole list))`)] THEN
  MATCH_MP_TAC SOURCE_POS_NAMED_CARRIER_MONO THEN
  MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC SOURCE_NESTED_VARIABLE_TYPED THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
  UNDISCH_TAC `source_posFrameMono S cval env phi ctx anc us ds(grp:(kname#kexpr)list)` THEN
  REWRITE_TAC[SOURCE_POS_FRAME_MONO] THEN
  DISCH_THEN(MP_TAC o SPECL[`D:source_lfp_datum`;`hi:num`;`source_dropRel k(rel:(num->V)->(num->V)->bool)`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[SOURCE_DROP_REL] THEN
  MAP_EVERY EXISTS_TAC[`rho:num->V`;`rho':num->V`] THEN ASM_REWRITE_TAC[]);;
let source_positivity_named_frame_theorems=["SOURCE_POS_NAMED_FRAME_MONO",SOURCE_POS_NAMED_FRAME_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NAMED FRAME VERIFIED] %s\n%!" name)source_positivity_named_frame_theorems;;
