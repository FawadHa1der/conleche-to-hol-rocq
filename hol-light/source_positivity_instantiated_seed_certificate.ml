(* Every actual outside-class seed supplies a certified root visit. The
   selected node retains its checked frame and all descendant records. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_certified_forest;;
open Source_positivity_tree;;
open Source_positivity_node_structure;;
open Source_positivity_node_frames;;
open Source_positivity_instantiated_cache;;
open Source_positivity_recorded_frames;;
open Source_positivity_instantiated_certificate;;
let SOURCE_POS_INST_SEED_CERTIFICATE = prove
 (`!r env ctx tbl key.
   ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx 0)(source_keyArgs key) /\
   source_posInstKeyRecord r env ctx tbl key ==>
   ?t. source_posKey t=key /\ source_posInstCertifiedForest r env ctx tbl[t]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_INST_KEY_RECORD] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SOURCE_POS_INST_DERIV_FORGET) THEN
  SUBGOAL_THEN `source_posNodeFrame r env ctx(SourcePosNode[][]key grp ts)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_NODE_FRAME;SOURCE_POS_OCC;SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP;SOURCE_POS_KIDS;LENGTH] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_POS_DERIV_TOP;SOURCE_POS_J_OCC;GSYM ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posNodeFrame r env ctx)(source_posForest ts)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_DERIV_NODE_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posInstNode ctx)(source_posForest[SourcePosNode[][]key grp ts])` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_POS_NODES;APPEND_NIL;ALL;SOURCE_POS_INST_NODE;SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP] THEN
    ASM_MESON_TAC[SOURCE_POS_INST_FRAME_GROUP;SOURCE_POS_INST_DERIV_NODES;SOURCE_POS_INST_NODE];ALL_TAC] THEN
  EXISTS_TAC `SourcePosNode[][]key grp ts` THEN
  ASM_REWRITE_TAC[SOURCE_POS_KEY;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST;SOURCE_POS_OCC;SOURCE_POS_NODES;APPEND_NIL;ALL] THEN
  MATCH_MP_TAC SOURCE_POS_TREE_RECORDS_NODE THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_INST_SEED_NODE = new_definition
 `source_posInstSeedNode r env ctx tbl key =
   @t. source_posKey t=key /\ source_posInstCertifiedForest r env ctx tbl[t]`;;
let SOURCE_POS_INST_SEED_NODE_SELECTED = prove
 (`!r env ctx tbl key.
   ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx 0)(source_keyArgs key) /\
   source_posInstKeyRecord r env ctx tbl key ==>
   source_posKey(source_posInstSeedNode r env ctx tbl key)=key /\
   source_posInstCertifiedForest r env ctx tbl[source_posInstSeedNode r env ctx tbl key]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_POS_INST_SEED_NODE] THEN CONV_TAC SELECT_CONV THEN
  MATCH_MP_TAC SOURCE_POS_INST_SEED_CERTIFICATE THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_INST_SEEDS_CERTIFIED = prove
 (`!seeds r env ctx tbl.
   ALL(\seed. ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx 0)(source_keyArgs(FST seed)))seeds /\
   ALL(\seed. source_posInstKeyRecord r env ctx tbl(FST seed))seeds ==>
   source_posInstCertifiedForest r env ctx tbl(MAP(\seed. source_posInstSeedNode r env ctx tbl(FST seed))seeds) /\
   (!seed. MEM seed seeds ==> source_posKey(source_posInstSeedNode r env ctx tbl(FST seed))=FST seed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_INST_CERTIFIED_MAP THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_POS_INST_SEED_NODE_SELECTED];
    ASM_MESON_TAC[ALL_MEM;SOURCE_POS_INST_SEED_NODE_SELECTED]]);;
let source_positivity_instantiated_seed_certificate_theorems=[
 "SOURCE_POS_INST_SEED_CERTIFICATE",SOURCE_POS_INST_SEED_CERTIFICATE;
 "SOURCE_POS_INST_SEED_NODE_SELECTED",SOURCE_POS_INST_SEED_NODE_SELECTED;
 "SOURCE_POS_INST_SEEDS_CERTIFIED",SOURCE_POS_INST_SEEDS_CERTIFIED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED SEED CERTIFICATE VERIFIED] %s\n%!" name)source_positivity_instantiated_seed_certificate_theorems;;
