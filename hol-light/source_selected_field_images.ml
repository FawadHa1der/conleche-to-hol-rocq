(* The actual complete field valuation reads each earlier field at the
   same generated index. Later fields extend only the target valuation. *)
open Con_leche;;
open Source_partial_reading;;
open Source_restored_range;;
open Source_field_open_frame;;
open Source_field_open_images;;
open Source_target_class_bounded_readings;;
open Source_candidate_hole_prefix;;
open Source_recursive_frame_shift;;
open Source_former_parameters;;
open Source_block_constructors;;
open Source_member_holes;;
open Source_syntax;;
let SOURCE_PARTIAL_IMAGES_TARGET_EXTEND = prove
 (`!S cval env phi f ds dt rho target xs.
   source_partialImages S cval env phi f ds dt rho target /\ source_restoreRange ds dt f ==>
   source_partialImages S cval env phi f ds(dt+LENGTH(xs:V list))rho(source_consValues xs target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PARTIAL_IMAGES] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `i:num`(REWRITE_RULE[SOURCE_PARTIAL_IMAGES]
   (ASSUME `source_partialImages S cval env phi f ds dt rho target`))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPEC `i:num`(REWRITE_RULE[SOURCE_RESTORE_RANGE]
   (ASSUME `source_restoreRange ds dt f`))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `(f:num->kexpr option)i`(cases "option")) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `i<dt` ASSUME_TAC THENL [ASM_MESON_TAC[LE_SUC_LT];ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_HOLE_PREFIX_VALUE];
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `dt:num`;`LENGTH(xs:V list)`;`a:kexpr`;`source_consValues xs(target:num->V)`]SOURCE_BOUNDED_READING_DROP) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[SOURCE_DROP_FRAME_CONS] THEN DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;
let SOURCE_FIELD_OPEN_RESTORE_RANGE = prove
 (`!f ds dt n. source_restoreRange ds dt f ==>
   source_restoreRange(ds+n)(dt+n)(source_fieldOpenImages f ds dt)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RESTORE_RANGE] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i<ds` THENL
   [ASM_REWRITE_TAC[SOURCE_FIELD_OPEN_IMAGES] THEN
    MP_TAC(SPEC `i:num`(REWRITE_RULE[SOURCE_RESTORE_RANGE](ASSUME `source_restoreRange ds dt f`))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    STRUCT_CASES_TAC(ISPEC `(f:num->kexpr option)i`(cases "option")) THEN REWRITE_TAC[] THEN MESON_TAC[LE_TRANS;LE_ADD];
    MP_TAC(REWRITE_RULE[NOT_LT;LE_EXISTS](ASSUME `~(i<ds)`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
    REWRITE_TAC[SOURCE_FIELD_OPEN_IMAGES_FRESH;SOURCE_FVARRANGE;LE_SUC_LT;LT_ADD_LCANCEL] THEN
    UNDISCH_TAC `ds+j<ds+n` THEN REWRITE_TAC[LT_ADD_LCANCEL]]);;
let SOURCE_SELECTED_FIELD_PARTIAL_IMAGES = prove
 (`!S cval env phi f ds dt rho target fields i.
   source_partialImages S cval env phi f ds dt rho target /\ source_restoreRange ds dt f /\ i<=LENGTH(fields:V list) ==>
   source_partialImages S cval env phi(source_fieldOpenImages f ds dt)(ds+i)(dt+LENGTH fields)
    (source_consValues(source_take i fields)rho)(source_consValues fields target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_take i(fields:V list))=i` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TAKE_LENGTH_EQ THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `f:num->kexpr option`;`ds:num`;`dt:num`;`rho:num->V`;`target:num->V`;`source_take i(fields:V list)`]
   SOURCE_FIELD_OPEN_PARTIAL_IMAGES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ASSUME `LENGTH(source_take i(fields:V list))=i`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_restoreRange(ds+i)(dt+i)(source_fieldOpenImages f ds dt)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_OPEN_RESTORE_RANGE THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `source_fieldOpenImages f ds dt`;`ds+i`;`dt+i`;`source_consValues(source_take i(fields:V list))rho`;
   `source_consValues(source_take i(fields:V list))target`;`source_drop i(fields:V list)`]
   SOURCE_PARTIAL_IMAGES_TARGET_EXTEND) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM SOURCE_CONS_VALUES_APPEND;SOURCE_TAKE_DROP;SOURCE_DROP_LENGTH] THEN
  SUBGOAL_THEN `(dt+i)+(LENGTH(fields:V list)-i)=dt+LENGTH fields` SUBST1_TAC THENL
   [SUBGOAL_THEN `i+(LENGTH(fields:V list)-i)=LENGTH fields` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[ADD_SYM] THEN MATCH_MP_TAC SUB_ADD THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[GSYM ADD_ASSOC]];REWRITE_TAC[]]);;
let source_selected_field_images_theorems=[
 "SOURCE_PARTIAL_IMAGES_TARGET_EXTEND",SOURCE_PARTIAL_IMAGES_TARGET_EXTEND;
 "SOURCE_FIELD_OPEN_RESTORE_RANGE",SOURCE_FIELD_OPEN_RESTORE_RANGE;
 "SOURCE_SELECTED_FIELD_PARTIAL_IMAGES",SOURCE_SELECTED_FIELD_PARTIAL_IMAGES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SELECTED FIELD IMAGES VERIFIED] %s\n%!" name)source_selected_field_images_theorems;;
