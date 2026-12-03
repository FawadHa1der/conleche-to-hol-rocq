(* A seed visit has exactly the stored generated class datum, valuation
   and interpreted parameter prefix. Only its lower frame base differs. *)
open Con_leche;;
open Source_seed_frame_compatibility;;
open Source_generated_stored_maps;;
open Source_positivity_admissible_values;;
open Source_positivity_node_frames;;
open Source_positivity_selected_datum;;
open Source_nest_root;;
open Source_nest_records;;
open Source_class_frame_compatibility;;
let SOURCE_SEED_OCCURRENCE_COMPATIBLE = prove
 (`!S cval env phi rho prefix blocks current g rd ctx holes rows initial child c.
   let major=source_storedClassMajor g rd c in
   let D=source_storedClassData(APPEND blocks[current])g rd c in
   let node=source_posIndexedNode rows child in
   c<LENGTH(source_readClasses rd) /\ 0<child /\ source_posAnc node=[] /\
   source_posKey node=FST(source_nestSeedOf ctx holes(source_majorInd major)(source_majorLevels major)
     (source_majorArgs major)(source_majorNumParams major)) /\
   ALL(\e. source_fvarRange e<=source_hiAt ctx 0 /\ source_bvarBound e=0)(source_keyArgs(source_posKey node)) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   MAP source_eraseFVarTys(source_ctxParams ctx)=source_openPhs(source_ctxNumParams ctx)0 /\
   ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_majorArgs major) /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) ==>
   source_classCompatible(LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)
    (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)
    (source_posDatum blocks current rows child)(source_posLevels blocks current rows phi child)
    (source_posTrueFrame S cval env phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix rho)child)
    (source_storedClassMember(APPEND blocks[current])g rd c)c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(child=0)` ASSUME_TAC THENL [ASM_MESON_TAC[LT_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `source_posDatum blocks current rows child=source_storedClassData(APPEND blocks[current])g rd c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_POS_DATUM;SOURCE_NEST_SEED_OF;FST;SOURCE_KEYNAME;SOURCE_STORED_CLASS_DATA];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_COMPATIBLE] THEN ASM_REWRITE_TAC[SOURCE_POS_LEVELS;SOURCE_STORED_CLASS_LEVELS;
    SOURCE_NEST_SEED_OF;FST;SOURCE_KEYLEVELS] THEN
  REWRITE_TAC[SOURCE_STORED_CLASS_PARAMS;SOURCE_POS_TRUE_FRAME] THEN
  ASM_REWRITE_TAC[SOURCE_POS_ANCESTOR;LENGTH] THEN
  MATCH_MP_TAC SOURCE_SEED_FRAME_SAME_PARAMETERS THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST_ASSUM(fun th->let th'=REWRITE_RULE[
    ASSUME `source_posKey(source_posIndexedNode rows child)=FST(source_nestSeedOf ctx holes
     (source_majorInd(source_storedClassMajor g rd c))(source_majorLevels(source_storedClassMajor g rd c))
     (source_majorArgs(source_storedClassMajor g rd c))(source_majorNumParams(source_storedClassMajor g rd c)))`]th in
    ACCEPT_TAC th'));;
let source_seed_occurrence_compatible_theorems=["SOURCE_SEED_OCCURRENCE_COMPATIBLE",SOURCE_SEED_OCCURRENCE_COMPATIBLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEED OCCURRENCE COMPATIBLE VERIFIED] %s\n%!" name)source_seed_occurrence_compatible_theorems;;
