(* Each generated outside class retains a concrete certified seed visit in
   the accepted forest, even if the operational cache reused its key. *)
open Con_leche;;
open Source_class_seed_instances;;
open Source_positivity_bound_seed_certificate;;
open Source_positivity_bound_certificate;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_selected_root_occurrence;;
let SOURCE_GENERATED_SEED_OCCURRENCE = prove
 (`!r normalEnv env ctx tbl base holes front classes generated p tys major roots rows.
   source_classesNfs r env p tys tbl classes=INR generated /\ MEM major generated /\ source_majorMember major=NONE /\
   roots=APPEND front(MAP(\seed. source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))
    (source_classSeeds ctx holes classes)) /\
   source_posBoundCertifiedForest r normalEnv ctx tbl base roots /\
   (!seed. MEM seed(source_classSeeds ctx holes classes) ==>
    source_posKey(source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))=FST seed) /\
   rows=source_posAnnotateForest roots 1 0 ==>
   ?child. 0<child /\ child<1+LENGTH(source_posForest roots) /\
    source_posParent rows child=0 /\ source_posAncestor rows child=[] /\
    source_posAnc(source_posIndexedNode rows child)=[] /\
    source_posKey(source_posIndexedNode rows child)=
     FST(source_nestSeedOf ctx holes(source_majorInd major)
      (source_majorLevels major)(source_majorArgs major)(source_majorNumParams major))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `seed=source_nestSeedOf ctx holes(source_majorInd major)
    (source_majorLevels major)(source_majorArgs major)(source_majorNumParams major)` THEN
  ABBREV_TAC `u=source_posBoundSeedNode r normalEnv ctx tbl base(FST(seed:source_nest_key#num))` THEN
  SUBGOAL_THEN `MEM(seed:source_nest_key#num)(source_classSeeds ctx holes classes)` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_classSeeds ctx holes generated=
     source_classSeeds ctx holes classes` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC SOURCE_CLASSES_NFS_SEEDS THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`tbl:source_nest_ctor_nf list`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "seed" THEN MATCH_MP_TAC SOURCE_OUTSIDE_MAJOR_SEED_MEMBER THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(u:source_pos_tree)roots /\ source_posKey u=FST(seed:source_nest_key#num)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ASSUME `roots=APPEND front(MAP(\seed. source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))
       (source_classSeeds ctx holes classes))`;MEM_APPEND] THEN
      DISJ2_TAC THEN REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `seed:source_nest_key#num` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN REFL_TAC;
      EXPAND_TAC "u" THEN ASM_MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posNodeFrame r normalEnv ctx)(source_posForest roots) /\ source_posOcc u=[]`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_posBoundCertifiedForest r normalEnv ctx tbl base roots` THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST] THEN
    STRIP_TAC THEN ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`r:source_calls`;`normalEnv:kenv`;
    `ctx:source_nest_ctx`;`u:source_pos_tree`]SOURCE_POS_SELECTED_ROOT_OCCURRENCE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `child:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `child:num` THEN ASM_REWRITE_TAC[]);;
let source_generated_seed_occurrence_theorems=[
 "SOURCE_GENERATED_SEED_OCCURRENCE",SOURCE_GENERATED_SEED_OCCURRENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED SEED OCCURRENCE VERIFIED] %s\n%!" name)source_generated_seed_occurrence_theorems;;
