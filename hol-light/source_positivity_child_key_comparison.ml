(* The named child keeps its exact key while cache reuse may reset its
   ancestor stack. Bounded key arguments make the executed restoration
   agree with that child's own restoration, without equating frames. *)
open Con_leche;;
open Source_positivity_node_frames;;
open Source_hole_readback;;
open Source_field_open_images;;
open Source_nest_records;;
let SOURCE_POS_NODE_KEY_RESTORATION = prove
 (`!r env ctx u prog f. source_posNodeFrame r env ctx u /\ source_posOcc u=prog /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) ==>
   MAP(source_replaceFVars f)(source_keyArgs(source_posKey u))=
    MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc u)))(source_keyArgs(source_posKey u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(source_posAnc u=prog \/ source_posAnc u=[]) /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_hiAt ctx(LENGTH(source_posAnc u)))
    (source_keyArgs(source_posKey u))` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [UNDISCH_TAC `source_posNodeFrame r env ctx u` THEN REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_REPLACE_FVARS_CONGR_BELOW THEN EXISTS_TAC `source_hiAt ctx(LENGTH(source_posAnc u))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    DISJ_CASES_TAC(ASSUME `source_posAnc u=prog \/ source_posAnc u=[]`) THENL
     [MP_TAC(SPEC `i:num`(ASSUME `!i. i<source_hiAt ctx(LENGTH(prog:source_nest_hole list)) ==> f i=source_nestHoleImg ctx prog i`)) THEN
      ANTS_TAC THENL
       [ACCEPT_TAC(REWRITE_RULE[ASSUME `source_posAnc u=prog`](ASSUME `i<source_hiAt ctx(LENGTH(source_posAnc u))`));
        ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `i<source_hiAt ctx 0` ASSUME_TAC THENL
       [ACCEPT_TAC(REWRITE_RULE[ASSUME `source_posAnc u=[]`;LENGTH](ASSUME `i<source_hiAt ctx(LENGTH(source_posAnc u))`));ALL_TAC] THEN
      SUBGOAL_THEN `i<source_hiAt ctx(LENGTH(prog:source_nest_hole list))` ASSUME_TAC THENL
       [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `source_hiAt ctx 0` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES;ADD_ASSOC;LE_ADD];ALL_TAC] THEN
      SUBGOAL_THEN `f i=source_nestHoleImg ctx prog i` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
      MP_TAC(SPECL[`prog:source_nest_hole list`;`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`i:num`]
       SOURCE_NEST_HOLE_IMG_APPEND) THEN
      ASM_REWRITE_TAC[LENGTH;APPEND_NIL]];
    MP_TAC(SPEC `a:kexpr`(REWRITE_RULE[GSYM ALL_MEM](ASSUME
     `ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_hiAt ctx(LENGTH(source_posAnc u)))
      (source_keyArgs(source_posKey u))`))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[]]]);;
let SOURCE_POS_NODE_NAMED_KEY_COMPARISON = prove
 (`!r normalEnv env ctx u prog f p tys major name us leaf np.
   source_posNodeFrame r normalEnv ctx u /\ source_posOcc u=prog /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_posKey u=SourceNestKey name us(source_take np(getAppArgs leaf)) /\
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    us(MAP(source_replaceFVars f)(source_take np(getAppArgs leaf)))=INR T ==>
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    (source_keyLevels(source_posKey u))
    (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc u)))(source_keyArgs(source_posKey u)))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`ctx:source_nest_ctx`;`u:source_pos_tree`;
    `prog:source_nest_hole list`;`f:num->kexpr option`]SOURCE_POS_NODE_KEY_RESTORATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `MAP(source_replaceFVars f)(source_keyArgs(source_posKey u))=
    MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc u)))(source_keyArgs(source_posKey u))`)] THEN
  REWRITE_TAC[ASSUME `source_posKey u=SourceNestKey name us(source_take np(getAppArgs leaf))`;
    SOURCE_KEYLEVELS;SOURCE_KEYARGS] THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_POS_NODE_OPENED_KEY_COMPARISON = prove
 (`!r normalEnv env ctx u prog f p tys major name us leaf np d dt.
   source_posNodeFrame r normalEnv ctx u /\ source_posOcc u=prog /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_hiAt ctx(LENGTH prog)<=d /\
   source_posKey u=SourceNestKey name us(source_take np(getAppArgs leaf)) /\
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    us(MAP(source_replaceFVars(source_fieldOpenImages f d dt))(source_take np(getAppArgs leaf)))=INR T ==>
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    (source_keyLevels(source_posKey u))
    (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc u)))(source_keyArgs(source_posKey u)))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`u:source_pos_tree`;
    `prog:source_nest_hole list`;`source_fieldOpenImages f d dt`;`p:source_block_shape`;`tys:kexpr list`;
    `major:source_target_major`;`name:kname`;`us:klevel list`;`leaf:kexpr`;`np:num`]
    SOURCE_POS_NODE_NAMED_KEY_COMPARISON) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i<d` ASSUME_TAC THENL [ASM_MESON_TAC[LTE_TRANS];ASM_SIMP_TAC[SOURCE_FIELD_OPEN_IMAGES]];
    DISCH_THEN ACCEPT_TAC]);;
let source_positivity_child_key_comparison_theorems=[
 "SOURCE_POS_NODE_KEY_RESTORATION",SOURCE_POS_NODE_KEY_RESTORATION;
 "SOURCE_POS_NODE_NAMED_KEY_COMPARISON",SOURCE_POS_NODE_NAMED_KEY_COMPARISON;
 "SOURCE_POS_NODE_OPENED_KEY_COMPARISON",SOURCE_POS_NODE_OPENED_KEY_COMPARISON];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CHILD KEY COMPARISON VERIFIED] %s\n%!" name)source_positivity_child_key_comparison_theorems;;
