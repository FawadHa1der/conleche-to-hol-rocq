(* Historical and installed occurrence frames agree by exact retained
   readings of their concrete restored images and key arguments. No
   equality of environments or external semantic callback is used. *)
open Con_leche;;
open Source_partial_reading;;
open Source_positivity_admissible_values;;
open Source_positivity_readback_context;;
open Source_stored_group_relation;;
open Source_resolution_reading;;
open Source_resolution_fields;;
open Source_typed_field_transfer;;
open Source_declaration_checks;;
let SOURCE_RETAINED_READBACK_FRAME = prove
 (`!S cval env next out phi f ds dt target.
   source_retainedNames cval env next out /\
   (!i h. i<ds /\ f i=SOME h ==> source_constsResolve env h) ==>
   source_readbackFrame S next out phi f ds dt target=
   source_readbackFrame S cval env phi f ds dt target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `list_of_seq(\i. interp S next out(source_readAt dt(source_partialImage f i))phi target)ds=
    list_of_seq(\i. interp S cval env(source_readAt dt(source_partialImage f i))phi target)ds` ASSUME_TAC THENL
   [REWRITE_TAC[LIST_EQ;LENGTH_LIST_OF_SEQ] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC SOURCE_RESOLVE_READ_AT] THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
     (ISPEC `(f:num->kexpr option)i`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_PARTIAL_IMAGE;SOURCE_CONSTS_RESOLVE] THEN
    MP_TAC(SPECL[`i:num`;`h:kexpr`](ASSUME
     `!i h. i<ds /\ f i=SOME h ==> source_constsResolve env h`)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
    ASM_REWRITE_TAC[SOURCE_READBACK_FRAME]]);;
let SOURCE_RETAINED_GROUP_KEY_FRAME = prove
 (`!S cval env next out phi hi ds rho.
   source_retainedNames cval env next out /\ ALL(source_constsResolve env)ds ==>
   source_groupKeyFrame S next out phi hi ds rho=source_groupKeyFrame S cval env phi hi ds rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `MAP(\e. interp S next out(source_readAt hi e)phi rho)ds=
    MAP(\e. interp S cval env(source_readAt hi e)phi rho)ds` ASSUME_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC SOURCE_RESOLVE_READ_AT] THEN
    MP_TAC(REWRITE_RULE[GSYM ALL_MEM](ASSUME `ALL(source_constsResolve env)(ds:kexpr list)`)) THEN
    DISCH_THEN(MP_TAC o SPEC `e:kexpr`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
    ASM_REWRITE_TAC[SOURCE_GROUP_KEY_FRAME]]);;
let SOURCE_POS_RETAINED_TRUE_FRAME = prove
 (`!S cval env next out phi ctx rows initial dt target b.
   source_retainedNames cval env next out /\
   (!i h. i<source_hiAt ctx(LENGTH(source_posAncestor rows b)) /\
    source_nestHoleImg ctx(source_posAncestor rows b)i=SOME h ==> source_constsResolve env h) /\
   ALL(source_constsResolve env)(source_keyArgs(source_posKey(source_posIndexedNode rows b))) ==>
   source_posTrueFrame S next out phi ctx rows initial dt target b=
   source_posTrueFrame S cval env phi ctx rows initial dt target b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_TRUE_FRAME] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `source_posReadback S next out phi ctx(source_posAncestor rows b)dt target=
    source_posReadback S cval env phi ctx(source_posAncestor rows b)dt target` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_POS_READBACK] THEN MATCH_MP_TAC SOURCE_RETAINED_READBACK_FRAME THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_RETAINED_GROUP_KEY_FRAME THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_positivity_retained_frames_theorems=[
 "SOURCE_RETAINED_READBACK_FRAME",SOURCE_RETAINED_READBACK_FRAME;
 "SOURCE_RETAINED_GROUP_KEY_FRAME",SOURCE_RETAINED_GROUP_KEY_FRAME;
 "SOURCE_POS_RETAINED_TRUE_FRAME",SOURCE_POS_RETAINED_TRUE_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RETAINED FRAMES VERIFIED] %s\n%!" name)source_positivity_retained_frames_theorems;;
