(* Later generated binders preserve actual readback images bounded by
   the earlier prefix. No equality of candidate frames is assumed. *)
open Con_leche;;
open Source_partial_reading;;
open Source_restored_range;;
open Source_target_class_bounded_readings;;
open Source_candidate_hole_prefix;;
open Source_recursive_frame_shift;;
open Source_syntax;;
let SOURCE_RESTORE_RANGE_MONO = prove
 (`!src first second f. source_restoreRange src first f /\ first<=second ==>
   source_restoreRange src second f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RESTORE_RANGE] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `i:num`(ASSUME `!i. i<src ==> (match (f:num->kexpr option)i with NONE -> SUC i<=first | SOME e -> source_fvarRange e<=first)`)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `(f:num->kexpr option)i`(cases "option")) THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[LE_TRANS]);;
let SOURCE_READBACK_EXTENDED_IMAGES = prove
 (`!S cval env phi f ds dt target xs.
   source_restoreRange ds dt f /\ (!i h. i<ds /\ f i=SOME h ==> source_bvarBound h=0) ==>
   source_partialImages S cval env phi f ds(dt+LENGTH(xs:V list))
    (source_readbackFrame S cval env phi f ds dt target)(source_consValues xs target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PARTIAL_IMAGES] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_READBACK_FRAME_INDEX] THEN
  MP_TAC(SPEC `i:num`(REWRITE_RULE[SOURCE_RESTORE_RANGE](ASSUME `source_restoreRange ds dt f`))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)(ISPEC `(f:num->kexpr option)i`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_PARTIAL_IMAGE] THEN DISCH_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES] THEN MATCH_MP_TAC SOURCE_HOLE_PREFIX_VALUE THEN
    ASM_MESON_TAC[LE_SUC_LT];
    SUBGOAL_THEN `source_bvarBound h=0` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL[`i:num`;`h:kexpr`](ASSUME `!i h. i<ds /\ f i=SOME h ==> source_bvarBound h=0`)) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `dt:num`;`LENGTH(xs:V list)`;`h:kexpr`;`source_consValues xs(target:num->V)`]SOURCE_BOUNDED_READING_DROP) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[SOURCE_DROP_FRAME_CONS] THEN DISCH_THEN ACCEPT_TAC]]);;
let source_readback_extended_images_theorems=[
 "SOURCE_RESTORE_RANGE_MONO",SOURCE_RESTORE_RANGE_MONO;
 "SOURCE_READBACK_EXTENDED_IMAGES",SOURCE_READBACK_EXTENDED_IMAGES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READBACK EXTENDED IMAGES VERIFIED] %s\n%!" name)source_readback_extended_images_theorems;;
