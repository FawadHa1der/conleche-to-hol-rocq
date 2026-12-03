(* The typed leaf is read in the ambient valuation while its candidate
   root family keeps its exact declared valuation and tuple packing. *)
open Con_leche;;
open Source_positivity_graded_root_indices;;
open Source_graded_hole_index_fit;;
open Source_positivity_root_hole_values;;
open Source_positivity_hole_cases;;
open Source_positivity_hole_arity;;
open Source_candidate_hole_prefix;;
open Source_stored_group_values;;
open Source_type_context;;
let SOURCE_POS_AMBIENT_GRADED_ROOT_INDICES = prove
 (`!S cval env phi levels D ctx params X xs slot h m d candidate leaf ty values roots.
   SetTheory S /\ source_lfpTableShape D /\ source_lfpFormerSyntax D env /\
   source_ctxFind ctx=Env_find env /\ source_lfpNames D=source_ctxNames ctx /\
   LENGTH(source_ctxParams ctx)=LENGTH(source_lfpParams D) /\
   source_nestHoleAt ctx[]slot=SOME h /\
   m=source_lfpMember D(source_keyName(source_holeKey h)) /\
   d=source_hiAt ctx 0+LENGTH xs /\ candidate=source_consValues xs(source_lfpFrame S D levels params X) /\
   getAppFn leaf=EFVar slot ty /\ source_posFieldLeaf ctx[]leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx 0)leaf /\
   source_framedTypeAt S cval env phi candidate d leaf /\
   values=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf) ==>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels params(source_lfpIndices D m)values`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`levels:kname->num`;`ctx:source_nest_ctx`;`params:num->V`;
   `X:num->V`;`slot:num`;`h:source_nest_hole`]SOURCE_POS_ROOT_HOLE_VALUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[GSYM(ASSUME `m=source_lfpMember D(source_keyName(source_holeKey h))`)] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `slot<source_hiAt ctx 0` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_CASES) THEN
    ASM_REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  SUBGOAL_THEN `candidate(d-1-slot)=source_lfpHole S D levels params X m` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `candidate=source_consValues xs(source_lfpFrame S D levels params X)`;
     ASSUME `d=source_hiAt ctx 0+LENGTH(xs:V list)`] THEN
    MP_TAC(ISPECL[`xs:V list`;`source_hiAt ctx 0`;`slot:num`;`source_lfpFrame S D levels params X`]SOURCE_HOLE_PREFIX_VALUE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(getAppArgs leaf)+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_HOLE_LEAF_ARITY THEN
    MAP_EVERY EXISTS_TAC[`[]:source_nest_hole list`;`roots:source_pos_tree list`;`slot:num`;`ty:kexpr`] THEN
    REWRITE_TAC[LENGTH] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(getAppArgs leaf)=LENGTH(source_lfpIndices D m)` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `m=source_lfpMember D(source_keyName(source_holeKey h))`] THEN
    MATCH_MP_TAC SOURCE_POS_ROOT_HOLE_ARITY THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`slot:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`candidate:num->V`;
   `d:num`;`leaf:kexpr`]SOURCE_FRAMED_TYPE_AT_GRADE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MATCH_MP_TAC SOURCE_GRADED_HOLE_FAMILY_FIT THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`leaf:kexpr`;
   `slot:num`;`ty:kexpr`;`candidate:num->V`;`\vs:V list. st_app S(X m)(source_tupW S(source_lfpIndexLevel D levels m)vs)`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[ASSUME `values=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf)`;LENGTH_MAP] THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ASSUME `candidate(d-1-slot)=source_lfpHole S D levels params X m`;SOURCE_LFP_HOLE]]);;
let source_positivity_ambient_root_indices_theorems=["SOURCE_POS_AMBIENT_GRADED_ROOT_INDICES",SOURCE_POS_AMBIENT_GRADED_ROOT_INDICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT ROOT INDICES VERIFIED] %s\n%!" name)source_positivity_ambient_root_indices_theorems;;
