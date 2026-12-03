(* An indexed occurrence selects constructor checking from its own
   executed group traversal, including the exact parent child list. *)
open Con_leche;;
open Source_positivity_ctor_execution;;
open Source_positivity_frame_origin;;
open Source_positivity_node_frames;;
let SOURCE_POS_NODE_CTOR_EXECUTION = prove
 (`!r env ctx t cs cv nf.
   source_posNodeFrame r env ctx t /\
   source_nestGroupCtors ctx(LENGTH(source_keyArgs(source_posKey t)))(MAP FST(source_posGroup t))=INR cs /\
   MEM(cv,nf)cs ==>
   source_posCtorExecution r env ctx
    (source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t))
    (source_hiAt ctx(LENGTH(source_posAnc t))+LENGTH(source_posGroup t))
    (source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(MAP FST(source_posGroup t))
    (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH(source_posAnc t))+i)(SND p))(source_posGroup t))cv nf(source_posKids t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`source_posAnc t`;
   `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`source_posGroup t`;`source_posKids t`]
   SOURCE_POS_FRAME_ORIGIN) THEN
  ANTS_TAC THENL
   [ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[SOURCE_POS_NODE_FRAME](ASSUME `source_posNodeFrame r env ctx t`)));ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `cty:kexpr`
   (X_CHOOSE_THEN `selected:(constant_val#num)list`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `selected:(constant_val#num)list=cs` SUBST_ALL_TAC THENL
   [MP_TAC(ASSUME `source_nestGroupCtors ctx(LENGTH(source_keyArgs(source_posKey t)))(MAP FST(source_posGroup t))=INR selected`) THEN
    REWRITE_TAC[ASSUME `source_nestGroupCtors ctx(LENGTH(source_keyArgs(source_posKey t)))(MAP FST(source_posGroup t))=INR cs`;
     injectivity "sum"] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_SELECTED_CTOR_EXECUTION THEN EXISTS_TAC `cs:(constant_val#num)list` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_node_ctor_execution_theorems=["SOURCE_POS_NODE_CTOR_EXECUTION",SOURCE_POS_NODE_CTOR_EXECUTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE CTOR EXECUTION VERIFIED] %s\n%!" name)source_positivity_node_ctor_execution_theorems;;
