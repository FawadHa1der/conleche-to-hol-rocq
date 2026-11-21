(* The retained accepted root constructor derivations provide the root
   portion of the certified node list, with their exact chosen forests. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_root_records;;
open Source_positivity_certified_forest;;
open Source_positivity_node_structure;;
open Source_positivity_node_frames;;
let SOURCE_POS_ROOT_FOREST_FRAMES = prove
 (`!css r env ctx holes forests.
   ALL2(\cs ts. source_posDeriv r env ctx
    (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests ==>
   ALL(\t. source_posOcc t=[])(source_flat forests) /\
   ALL(source_posNodeFrame r env ctx)(source_posForest(source_flat forests))`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `forests:(source_pos_tree list)list`(cases "list")) THEN
    REWRITE_TAC[ALL2;SOURCE_FLAT;SOURCE_POS_NODES;ALL];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `forests:(source_pos_tree list)list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `ts:source_pos_tree list`(X_CHOOSE_THEN `tss:(source_pos_tree list)list` SUBST1_TAC))) THEN
  REWRITE_TAC[ALL2;SOURCE_FLAT;SOURCE_POS_FOREST_APPEND;ALL_APPEND] THEN STRIP_TAC THEN
  REMOVE_THEN "IH"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `tss:(source_pos_tree list)list`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SOURCE_POS_DERIV_TOP) THEN
  REWRITE_TAC[SOURCE_POS_J_OCC] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SOURCE_POS_DERIV_NODE_FRAMES) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_POS_ROOT_CERTIFICATE = prove
 (`!r env ctx holes css tbl. source_posRootRecords r env ctx holes css tbl ==>
   ?forests.
    ALL2(\cs ts. source_posDeriv r env ctx
     (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests /\
    source_posCertifiedForest r env ctx tbl(source_flat forests)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_ROOT_RECORDS] THEN STRIP_TAC THEN
  EXISTS_TAC `forests:(source_pos_tree list)list` THEN ASM_REWRITE_TAC[SOURCE_POS_CERTIFIED_FOREST] THEN
  MATCH_MP_TAC SOURCE_POS_ROOT_FOREST_FRAMES THEN
  MAP_EVERY EXISTS_TAC[`css:((constant_val#num)list)list`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let source_positivity_certified_roots_theorems=[
 "SOURCE_POS_ROOT_FOREST_FRAMES",SOURCE_POS_ROOT_FOREST_FRAMES;
 "SOURCE_POS_ROOT_CERTIFICATE",SOURCE_POS_ROOT_CERTIFICATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CERTIFIED ROOTS VERIFIED] %s\n%!" name)source_positivity_certified_roots_theorems;;
