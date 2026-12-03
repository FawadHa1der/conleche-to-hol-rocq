(* Fresh generated field values extend the actual restoration frame by
   the identical values on each side, including proof-valued entries. *)
open Con_leche;;
open Source_field_open_images;;
open Source_partial_reading;;
open Source_restored_range;;
open Source_reading_lift;;
open Source_prefix_values;;
open Source_member_holes;;
open Source_ctor_return;;
let SOURCE_FIELD_OPEN_PARTIAL_IMAGES = prove
 (`!S cval env phi f ds dt rho target xs.
   source_partialImages S cval env phi f ds dt rho target /\ source_restoreRange ds dt f ==>
   source_partialImages S cval env phi(source_fieldOpenImages f ds dt)
    (ds+LENGTH xs)(dt+LENGTH xs)(source_consValues xs rho)(source_consValues xs target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PARTIAL_IMAGES] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i<ds` THENL
   [REWRITE_TAC[SOURCE_FIELD_OPEN_IMAGES] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `i:num`(REWRITE_RULE[SOURCE_PARTIAL_IMAGES]
      (ASSUME `source_partialImages S cval env phi f ds dt rho target`))) THEN
    MP_TAC(SPEC `i:num`(REWRITE_RULE[SOURCE_RESTORE_RANGE](ASSUME `source_restoreRange ds dt f`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
      (ISPEC `(f:num->kexpr option)i`(cases "option")) THEN ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THENL
     [SUBGOAL_THEN `i<dt` ASSUME_TAC THENL [ASM_MESON_TAC[LE_SUC_LT];ALL_TAC] THEN
      ASM_SIMP_TAC[SOURCE_OFFSET_ADD] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
      ASM_REWRITE_TAC[SOURCE_CONS_VALUES_OUTER];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_BOUNDS_LIFT_READ;SOURCE_OFFSET_ADD] THEN
      ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[SOURCE_CONS_VALUES_OUTER]];
    MP_TAC(REWRITE_RULE[NOT_LT;LE_EXISTS](ASSUME `~(i<ds)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `j<LENGTH(xs:V list)` ASSUME_TAC THENL [ASM_MESON_TAC[LT_ADD_LCANCEL];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_FIELD_OPEN_IMAGES_FRESH;SOURCE_BVARBOUND;SOURCE_READ_AT;SOURCE_CLOSEN;interp;
      ADD_CLAUSES;SOURCE_BLOCK_HOLE_INDEX] THEN ASM_SIMP_TAC[SOURCE_CONS_VALUES_INDEX]]);;
let SOURCE_FIELD_OPEN_READING = prove
 (`!e S cval env phi f ds dt rho target xs.
   source_partialImages S cval env phi f ds dt rho target /\ source_restoreRange ds dt f /\
   source_fvarRange e<=ds+LENGTH xs /\ source_bvarBound e=0 ==>
   interp S cval env(source_readAt(dt+LENGTH xs)(source_replaceFVars(source_fieldOpenImages f ds dt)e))phi
     (source_consValues xs target)=
   interp S cval env(source_readAt(ds+LENGTH xs)e)phi(source_consValues xs rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_PARTIAL_REPLACEMENT_READ_AT THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FIELD_OPEN_PARTIAL_IMAGES THEN ASM_REWRITE_TAC[]);;
let source_field_open_frame_theorems=[
 "SOURCE_FIELD_OPEN_PARTIAL_IMAGES",SOURCE_FIELD_OPEN_PARTIAL_IMAGES;
 "SOURCE_FIELD_OPEN_READING",SOURCE_FIELD_OPEN_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIELD OPEN FRAME VERIFIED] %s\n%!" name)source_field_open_frame_theorems;;
