(* A real deeper group receives the whole admissible valuation, including
   its checked variable context, off-hole restoration and every owner law. *)
open Con_leche;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_child_hole_values;;
open Source_positivity_group_readback_agreement;;
open Source_positivity_candidate_stack;;
open Source_positivity_node_index_domains;;
open Source_positivity_ambient_values;;
open Source_positivity_readback_context;;
let SOURCE_POS_AMBIENT_CHILD_GROUP_ADMISSIBLE = prove
 (`!S cval env phi rootPhi r ctx base blocks current rows initial dt target b child t D sigma X G.
   SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_ctxFind ctx=Env_find env /\ LENGTH base=source_hiAt ctx 0 /\
   ~(b=0) /\ b<child /\ source_posParent rows child=b /\ t=source_posIndexedNode rows b /\
   D=source_posDatum blocks current rows b /\
   source_posAncestor rows child=source_posGroupStack ctx(source_posAnc t)
    (source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t) /\
   source_lfpFormerRecord S D env cval /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   (!n. MEM n(MAP FST(source_posGroup t)) <=> MEM n(source_lfpNames D)) /\
   source_posNodeFrame r env ctx t /\ source_posInstNode ctx t /\ source_nestStackClosed(source_posAnc t) /\
   ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)sigma /\
   source_lfpKeyContextAt S D env cval phi(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
    (source_hiAt ctx(LENGTH(source_posAnc t)))(source_posStackVariables ctx(source_posAnc t)base)
    (source_posReadback S cval env phi ctx(source_posAnc t)dt target) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(source_posLevels blocks current rows phi b))(source_lfpWidth D)
    (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma))X ==>
   source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target child
    (c_nestAddOwn(st_core S)G b(source_lfpWidth D)
     (source_lfpIndexSpace S D(source_posLevels blocks current rows phi b)
      (source_posTrueFrame S cval env phi ctx rows initial dt target b))X)
    (source_consValues(source_lfpGroupValues S D(source_posLevels blocks current rows phi b)
      (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma)
      X(source_posGroup t))sigma)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posAncestor rows b=source_posAnc t /\
   source_posLevels blocks current rows phi b=Level_substFn phi(source_lfpLparams D)(source_keyLevels(source_posKey t)) /\
   source_posTrueFrame S cval env phi ctx rows initial dt target b=
    source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))
      (source_posReadback S cval env phi ctx(source_posAnc t)dt target)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR;SOURCE_POS_LEVELS;SOURCE_POS_TRUE_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `source_agreeOff(source_closedHoles(source_hiAt ctx(LENGTH(source_posAnc t)))(source_ctxNumParams ctx)
    (source_hiAt ctx(LENGTH(source_posAnc t))))sigma(source_posReadback S cval env phi ctx(source_posAnc t)dt target)` ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES]
     (ASSUME `source_posAmbientAdmissibleValues S cval env phi rootPhi ctx base blocks current rows initial dt target b G sigma`)))) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `!m. m<source_lfpWidth D ==>
    source_teleEq S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(source_posLevels blocks current rows phi b)
     (source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma)
     (source_posTrueFrame S cval env phi ctx rows initial dt target b)(source_lfpIndices D m)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
     `r:source_calls`;`ctx:source_nest_ctx`;`t:source_pos_tree`;`source_posStackVariables ctx(source_posAnc t)base`;
     `sigma:num->V`;`source_posReadback S cval env phi ctx(source_posAnc t)dt target`]SOURCE_POS_NODE_INDEX_DOMAINS) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_POS_AMBIENT_ADMISSIBLE_VALUES] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
     `r:source_calls`;`ctx:source_nest_ctx`;`base:kexpr list`;`t:source_pos_tree`;`sigma:num->V`;`X:num->V`]
     SOURCE_POS_NODE_CANDIDATE_STACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
     `ctx:source_nest_ctx`;`source_posAnc t`;`dt:num`;`target:num->V`;`source_keyLevels(source_posKey t)`;
     `source_keyArgs(source_posKey t)`;`source_posGroup t`;`source_posStackVariables ctx(source_posAnc t)base`;
     `sigma:num->V`;`X:num->V`]SOURCE_POS_GROUP_READBACK_AGREEMENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rootPhi:kname->num`;`ctx:source_nest_ctx`;
     `base:kexpr list`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`rows:(source_pos_tree#num#num)list`;
     `initial:num->V`;`dt:num`;`target:num->V`;`b:num`;`child:num`;`source_posAnc t`;
     `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`source_posGroup t`;`sigma:num->V`;
     `source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t))sigma`;
     `X:num->V`;`G:num->num->V->V->bool`]SOURCE_POS_AMBIENT_CHILD_GROUP_HOLE_VALUES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ASM_REWRITE_TAC[]]]);;
let source_positivity_ambient_child_admissible_theorems=["SOURCE_POS_AMBIENT_CHILD_GROUP_ADMISSIBLE",SOURCE_POS_AMBIENT_CHILD_GROUP_ADMISSIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT CHILD ADMISSIBLE VERIFIED] %s\n%!" name)source_positivity_ambient_child_admissible_theorems;;
