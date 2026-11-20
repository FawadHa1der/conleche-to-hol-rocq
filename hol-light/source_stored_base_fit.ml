(* Actual stored fields are compared through their persisted canonical raw
   domains, so base independence does not presume syntactic closure of the
   normalized stored row. *)
open Con_leche;;
open Set_theory_tuple;;
open Source_stored_lfp_data;;
open Source_stored_lfp_signature;;
open Source_ctor_access;;
open Source_guarded_towers;;
open Source_stored_ctor_syntax;;
open Source_value_install;;
open Source_hole_spines;;
open Source_stored_base_frames;;
open Source_stored_canonical_bounds;;
open Source_stored_canonical_telescope;;
open Source_stored_canonical_domains;;
open Source_stored_ctor_field_length;;
open Source_stored_ctor_results;;
open Source_raw_field_base;;
open Source_field_reading_equality;;
let SOURCE_LFP_CTOR_BASE_SPINE = prove
 (`!S D env values phi base base' X m j cv nf fs.
   source_lfpFormerSyntax D env /\ source_lfpWidth D=source_lfpMembers D /\ LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\
   source_lfpParamSat S D phi(source_consValues values base) /\ source_lfpParamSat S D phi(source_consValues values base') /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(source_consValues values base))X /\
   source_nthOption(source_lfpFields D m)j=SOME fs ==>
   !xs. source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpFrame S D phi(source_consValues values base)X)fs xs <=>
    source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpFrame S D phi(source_consValues values base')X)fs xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(source_consValues values base'))X` ASSUME_TAC THENL
   [REWRITE_TAC[c_inTupleSpace] THEN ASM_MESON_TAC[SOURCE_LFP_INDEX_SPACE_BASE;c_inTupleSpace];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]SOURCE_LFP_CTOR_CANON_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `canon:kexpr` ASSUME_TAC) THEN
  SUBGOAL_THEN `source_fieldsEqual S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpFrame S D phi(source_consValues values base)X)
    fs(source_readCtorFields(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon) /\
   source_fieldsEqual S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpFrame S D phi(source_consValues values base')X)
    fs(source_readCtorFields(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_LFP_CTOR_CANON_FIELDS THEN MAP_EVERY EXISTS_TAC[`m:num`;`j:num`;`cv:constant_val`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `xs:V list` THEN
  SUBGOAL_THEN `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpFrame S D phi(source_consValues values base)X)
    (source_readCtorFields(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon)xs <=>
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpFrame S D phi(source_consValues values base')X)
    (source_readCtorFields(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon)xs` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM]SOURCE_RAW_FIELDS_AGREE) THEN
    EXISTS_TAC `LENGTH(source_lfpParams D)+source_lfpMembers D` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_LFP_CANONICAL_ROW_BOUNDS];MATCH_MP_TAC SOURCE_LFP_FRAME_BASE_PREFIX THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[SOURCE_FIELDS_EQUAL_SPINE]]);;
let SOURCE_LFP_CTOR_BASE_FIT = prove
 (`!S D env values phi base base' X m idx j cv nf fs xs.
   source_lfpFormerSyntax D env /\ source_lfpWidth D=source_lfpMembers D /\ LENGTH(values:V list)=LENGTH(source_lfpParams D) /\
   source_lfpCtorDomain S D m j cv nf /\ source_lfpCtorRawSyntax cv /\ source_lfpCtorResult D m j cv nf /\
   source_lfpParamSat S D phi(source_consValues values base) /\ source_lfpParamSat S D phi(source_consValues values base') /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi(source_consValues values base))X /\
   source_nthOption(source_lfpFields D m)j=SOME fs ==>
   (source_lfpFit S D phi(source_consValues values base)X m idx j xs <=> source_lfpFit S D phi(source_consValues values base')X m idx j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`values:V list`;`phi:kname->num`;`base:num->V`;`base':num->V`;
   `X:num->V`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`;`fs:kexpr list`]SOURCE_LFP_CTOR_BASE_SPINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `xs:V list`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH(fs:kexpr list)=nf` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CTOR_FIELDS_LENGTH THEN MAP_EVERY EXISTS_TAC
     [`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`phi:kname->num`;`source_consValues(values:V list)base`;`X:num->V`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT] THEN
  SUBGOAL_THEN `!gs. source_nthOption(source_lfpFields D m)j=SOME gs <=> gs=fs` ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN ASM_REWRITE_TAC[UNWIND_THM2] THEN
  ASM_CASES_TAC `source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpFrame S D phi(source_consValues values base)X)fs xs` THENL
   [ALL_TAC;ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=nf` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`m:num`;`j:num`;`cv:constant_val`;`nf:num`]SOURCE_LFP_CTOR_CANON_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `canon:kexpr` ASSUME_TAC) THEN
  SUBGOAL_THEN `source_getDefault(source_lfpResults D m)j[]=source_readCtorResults(LENGTH(source_lfpParams D)+source_lfpMembers D)nf canon` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RESULT_CANONICAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexValue S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpIndexLevel D phi m)
    (source_consValues xs(source_lfpFrame S D phi(source_consValues values base)X))(source_getDefault(source_lfpResults D m)j[])=
   source_indexValue S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi(source_lfpIndexLevel D phi m)
    (source_consValues xs(source_lfpFrame S D phi(source_consValues values base')X))(source_getDefault(source_lfpResults D m)j[])` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_INDEX_VALUE] THEN AP_TERM_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC INTERP_CLOSED THEN
    EXISTS_TAC `(LENGTH(source_lfpParams D)+source_lfpMembers D)+LENGTH(xs:V list)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_CLOSED_BOUND_LEGACY THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_LFP_CANONICAL_ROW_BOUNDS;ALL_MEM];
      MATCH_MP_TAC SOURCE_CONS_AGREE_BELOW THEN MATCH_MP_TAC SOURCE_LFP_FRAME_BASE_PREFIX THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[]]);;
let source_stored_base_fit_theorems=["SOURCE_LFP_CTOR_BASE_SPINE",SOURCE_LFP_CTOR_BASE_SPINE;"SOURCE_LFP_CTOR_BASE_FIT",SOURCE_LFP_CTOR_BASE_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED BASE FIT VERIFIED] %s\n%!" name)source_stored_base_fit_theorems;;
