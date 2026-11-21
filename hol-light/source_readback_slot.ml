(* Stack extension preserves the exact earlier free-variable slot, not
   merely the reading of a well-scoped key. *)
open Con_leche;;
open Source_partial_reading;;
open Source_hole_readback;;
let SOURCE_NEST_READBACK_SUFFIX_SLOT = prove
 (`!S cval env phi ctx prog prefix dt target i.
   i<source_hiAt ctx(LENGTH prog) ==>
   source_readbackFrame S cval env phi(source_nestHoleImg ctx(APPEND prefix prog))
    (source_hiAt ctx(LENGTH(APPEND prefix prog)))dt target
     (source_hiAt ctx(LENGTH(APPEND prefix prog))-1-i)=
   source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)
    (source_hiAt ctx(LENGTH prog))dt target(source_hiAt ctx(LENGTH prog)-1-i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<source_hiAt ctx(LENGTH(APPEND(prefix:source_nest_hole list)prog))` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THEN
    ASM_REWRITE_TAC[SOURCE_HI_AT;LENGTH_APPEND;GSYM ADD_ASSOC;LE_ADD_LCANCEL;LE_ADDR];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_READBACK_FRAME_INDEX;SOURCE_NEST_HOLE_IMG_APPEND;SOURCE_PARTIAL_IMAGE]);;
let SOURCE_OWNER_SLOT_OFFSET = prove
 (`!base outer group i. outer<=i ==>
   (base+outer+group)-1-(base+i)=group-1-(i-outer)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  REWRITE_TAC[ADD_SUB2] THEN
  ONCE_REWRITE_TAC[SOURCE_SUB_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)[ADD_SYM] THEN
  REWRITE_TAC[GSYM SOURCE_SUB_ASSOC;ADD_ASSOC;SUB_ADD_LCANCEL] THEN REWRITE_TAC[SOURCE_SUB_ASSOC;ADD_SYM]);;
let source_readback_slot_theorems=[
 "SOURCE_NEST_READBACK_SUFFIX_SLOT",SOURCE_NEST_READBACK_SUFFIX_SLOT;
 "SOURCE_OWNER_SLOT_OFFSET",SOURCE_OWNER_SLOT_OFFSET];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READBACK SLOT VERIFIED] %s\n%!" name)source_readback_slot_theorems;;
