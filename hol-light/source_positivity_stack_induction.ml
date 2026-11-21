(* Canonical contexts propagate along the actual finite forest. A cached
   node returns to the root context, exactly as its recorded execution does. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_node_frames;;
let SOURCE_POS_NODE_ANCESTOR = prove
 (`!r env ctx t. source_posNodeFrame r env ctx t ==>
   source_posAnc t=[] \/ source_posAnc t=source_posOcc t`,
  REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN MESON_TAC[]);;
let SOURCE_POS_STACK_INDUCTION = prove
 (`(!t. !r env ctx P.
   P([]:source_nest_hole list) /\ P(source_posOcc t) /\ ALL(source_posNodeFrame r env ctx)(source_posNodes t) /\
   (!u. MEM u(source_posNodes t) /\ P(source_posAnc u) ==>
    P(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))(source_posGroup u))) ==>
   ALL(\u. P(source_posAnc u))(source_posNodes t)) /\
  (!ts. !r env ctx P.
   P([]:source_nest_hole list) /\ ALL(\t. P(source_posOcc t))ts /\ ALL(source_posNodeFrame r env ctx)(source_posForest ts) /\
   (!u. MEM u(source_posForest ts) /\ P(source_posAnc u) ==>
    P(source_posGroupStack ctx(source_posAnc u)(source_keyLevels(source_posKey u))(source_keyArgs(source_posKey u))(source_posGroup u))) ==>
   ALL(\u. P(source_posAnc u))(source_posForest ts))`,
  MATCH_MP_TAC source_pos_tree_INDUCT THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC[`occ:source_nest_hole list`;`anc:source_nest_hole list`;`key:source_nest_key`;
     `grp:(kname#kexpr)list`;`kids:source_pos_tree list`] THEN DISCH_THEN(LABEL_TAC "IH") THEN
    MAP_EVERY X_GEN_TAC[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`P:source_nest_hole list->bool`] THEN
    REWRITE_TAC[SOURCE_POS_NODES;ALL;MEM;SOURCE_POS_OCC;SOURCE_POS_ANC] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(P:source_nest_hole list->bool)anc` ASSUME_TAC THENL
     [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`SourcePosNode occ anc key grp kids`]
       SOURCE_POS_NODE_ANCESTOR) THEN ASM_REWRITE_TAC[SOURCE_POS_ANC;SOURCE_POS_OCC] THEN ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "IH"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`P:source_nest_hole list->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(P:source_nest_hole list->bool)(source_posGroupStack ctx anc(source_keyLevels key)(source_keyArgs key)(grp:(kname#kexpr)list))`
       ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `SourcePosNode occ anc key grp kids`) THEN
        ASM_REWRITE_TAC[SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP];ALL_TAC] THEN
      SUBGOAL_THEN `ALL(\k. source_posOcc k=source_posGroupStack ctx anc(source_keyLevels key)(source_keyArgs key)(grp:(kname#kexpr)list))kids`
       ASSUME_TAC THENL
       [UNDISCH_TAC `source_posNodeFrame r env ctx(SourcePosNode occ anc key grp kids)` THEN
        REWRITE_TAC[SOURCE_POS_NODE_FRAME] THEN
        DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP;SOURCE_POS_KIDS] o
         CONJUNCT1 o CONJUNCT2 o CONJUNCT2);
        ASM_MESON_TAC[ALL_MEM]];
      ASM_MESON_TAC[]];REWRITE_TAC[]];
    REWRITE_TAC[SOURCE_POS_NODES;ALL];
    MAP_EVERY X_GEN_TAC[`t:source_pos_tree`;`ts:source_pos_tree list`] THEN
    DISCH_THEN(CONJUNCTS_THEN2(LABEL_TAC "IHt")(LABEL_TAC "IHts")) THEN
    MAP_EVERY X_GEN_TAC[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`P:source_nest_hole list->bool`] THEN
    REWRITE_TAC[SOURCE_POS_NODES;ALL;ALL_APPEND;MEM_APPEND] THEN STRIP_TAC THEN CONJ_TAC THENL
     [REMOVE_THEN "IHt"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`P:source_nest_hole list->bool`]) THEN
      ASM_MESON_TAC[];
      REMOVE_THEN "IHts"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`P:source_nest_hole list->bool`]) THEN
      ASM_MESON_TAC[]]]);;
let SOURCE_POS_ROOT_STACK_INDUCTION = prove
 (`!r env ctx roots P.
   ALL(\t. source_posOcc t=[])roots /\ ALL(source_posNodeFrame r env ctx)(source_posForest roots) /\
   P([]:source_nest_hole list) /\
   (!t. MEM t(source_posForest roots) /\ P(source_posAnc t) ==>
    P(source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))) ==>
   ALL(\t. P(source_posAnc t))(source_posForest roots)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(CONJUNCT2 SOURCE_POS_STACK_INDUCTION) THEN MAP_EVERY EXISTS_TAC
   [`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]);;
let source_positivity_stack_induction_theorems=[
 "SOURCE_POS_NODE_ANCESTOR",SOURCE_POS_NODE_ANCESTOR;
 "SOURCE_POS_STACK_INDUCTION",SOURCE_POS_STACK_INDUCTION;
 "SOURCE_POS_ROOT_STACK_INDUCTION",SOURCE_POS_ROOT_STACK_INDUCTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY STACK INDUCTION VERIFIED] %s\n%!" name)source_positivity_stack_induction_theorems;;
