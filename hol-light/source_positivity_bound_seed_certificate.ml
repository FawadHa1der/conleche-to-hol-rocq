(* The seed witness is selected with its binding certificate, so a later
   semantic interpretation cannot lose the instantiated frame evidence. *)
open Con_leche;;
open Source_positivity_bound_certificate;;
open Source_positivity_binding_induction;;
open Source_positivity_binding_goal;;
open Source_positivity_stack_variables;;
open Source_positivity_instantiated_cache;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_node_frames;;
open Source_positivity_node_structure;;
open Source_positivity_recorded_frames;;
open Source_positivity_tree;;
let SOURCE_POS_BOUND_SEED_CERTIFICATE = prove
 (`!S cval phi r env ctx tbl base key.
   source_callsSound S cval env phi r /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH base=source_hiAt ctx 0 /\ source_boundVariables base /\
   ALL(\a. source_frame(source_hiAt ctx 0)a /\ source_knownVariables base a)(source_keyArgs key) /\
   source_posInstKeyRecord r env ctx tbl key ==>
   ?t. source_posKey t=key /\ source_posBoundCertifiedForest r env ctx tbl base[t]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_INST_KEY_RECORD] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SOURCE_POS_INST_DERIV_FORGET) THEN
  SUBGOAL_THEN `ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_hiAt ctx 0)(source_keyArgs key)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `source_posNodeFrame r env ctx(SourcePosNode[][]key grp ts)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_NODE_FRAME;SOURCE_POS_OCC;SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP;SOURCE_POS_KIDS;LENGTH] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_POS_DERIV_TOP;SOURCE_POS_J_OCC;GSYM ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posNodeFrame r env ctx)(source_posForest ts)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_DERIV_NODE_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posInstNode ctx)(source_posForest[SourcePosNode[][]key grp ts])` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_NODES;APPEND_NIL;ALL;SOURCE_POS_INST_NODE;SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP] THEN
    ASM_MESON_TAC[SOURCE_POS_INST_FRAME_GROUP;SOURCE_POS_INST_DERIV_NODES;SOURCE_POS_INST_NODE];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posNodeBindings ctx base)(source_posForest ts)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
      `SourcePosFrame[](source_keyLevels key)(source_keyArgs key)grp`;`ts:source_pos_tree list`]
      SOURCE_POS_INST_DERIV_BINDINGS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`base:kexpr list`]) THEN
    ASM_REWRITE_TAC[SOURCE_POS_BINDING_J;SOURCE_POS_STACK_VARIABLES_NIL;LENGTH];ALL_TAC] THEN
  EXISTS_TAC `SourcePosNode[][]key grp ts` THEN
  ASM_REWRITE_TAC[SOURCE_POS_KEY;SOURCE_POS_BOUND_CERTIFIED_FOREST] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST;
     SOURCE_POS_OCC;SOURCE_POS_NODES;APPEND_NIL;ALL] THEN
    MATCH_MP_TAC SOURCE_POS_TREE_RECORDS_NODE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SOURCE_POS_NODES;APPEND_NIL;ALL;SOURCE_POS_NODE_BINDINGS;
     SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_STACK_VARIABLES_NIL;LENGTH]]);;
let SOURCE_POS_BOUND_SEED_NODE = new_definition
 `source_posBoundSeedNode r env ctx tbl base key =
   @t. source_posKey t=key /\ source_posBoundCertifiedForest r env ctx tbl base[t]`;;
let SOURCE_POS_BOUND_SEED_NODE_SELECTED = prove
 (`!S cval phi r env ctx tbl base key.
   source_callsSound S cval env phi r /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH base=source_hiAt ctx 0 /\ source_boundVariables base /\
   ALL(\a. source_frame(source_hiAt ctx 0)a /\ source_knownVariables base a)(source_keyArgs key) /\
   source_posInstKeyRecord r env ctx tbl key ==>
   source_posKey(source_posBoundSeedNode r env ctx tbl base key)=key /\
   source_posBoundCertifiedForest r env ctx tbl base[source_posBoundSeedNode r env ctx tbl base key]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_POS_BOUND_SEED_NODE] THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC SOURCE_POS_BOUND_SEED_CERTIFICATE THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_BOUND_SEEDS_CERTIFIED = prove
 (`!seeds S cval phi r env ctx tbl base.
   source_callsSound S cval env phi r /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH base=source_hiAt ctx 0 /\ source_boundVariables base /\
   ALL(\seed. ALL(\a. source_frame(source_hiAt ctx 0)a /\ source_knownVariables base a)(source_keyArgs(FST seed)))seeds /\
   ALL(\seed. source_posInstKeyRecord r env ctx tbl(FST seed))seeds ==>
   source_posBoundCertifiedForest r env ctx tbl base(MAP(\seed. source_posBoundSeedNode r env ctx tbl base(FST seed))seeds) /\
   (!seed. MEM seed seeds ==> source_posKey(source_posBoundSeedNode r env ctx tbl base(FST seed))=FST seed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_BOUND_CERTIFIED_MAP THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_POS_BOUND_SEED_NODE_SELECTED];
    ASM_MESON_TAC[ALL_MEM;SOURCE_POS_BOUND_SEED_NODE_SELECTED]]);;
let source_positivity_bound_seed_certificate_theorems=[
 "SOURCE_POS_BOUND_SEED_CERTIFICATE",SOURCE_POS_BOUND_SEED_CERTIFICATE;
 "SOURCE_POS_BOUND_SEED_NODE_SELECTED",SOURCE_POS_BOUND_SEED_NODE_SELECTED;
 "SOURCE_POS_BOUND_SEEDS_CERTIFIED",SOURCE_POS_BOUND_SEEDS_CERTIFIED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY BOUND SEED CERTIFICATE VERIFIED] %s\n%!" name)source_positivity_bound_seed_certificate_theorems;;
