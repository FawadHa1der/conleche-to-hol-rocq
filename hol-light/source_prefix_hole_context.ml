(* Actual generated member holes have exact entries in the extended
   semantic context, while their annotations retain the original context. *)
open Con_leche;;
open Source_iota_context_extension;;
open Source_variable_context;;
open Source_hole_satisfaction;;
open Source_hole_binding_scope;;
open Source_member_holes;;
let SOURCE_CONTEXT_LOOKUP_PREFIX = prove
 (`!prefix Gamma i. i<LENGTH prefix ==> ctx_lookup(APPEND prefix Gamma)i=ctx_lookup prefix i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_CONTEXT_LOOKUP_NTH;SOURCE_NTH_OPTION] THEN
  ASM_SIMP_TAC[EL_APPEND;LENGTH_APPEND] THEN ASM_MESON_TAC[LTE_TRANS;LE_ADD]);;
let SOURCE_READ_FIELDS_CONTEXT_LOOKUP = prove
 (`!tys d Gamma i A. source_nthOption tys i=SOME A ==>
   ctx_lookup(APPEND(REVERSE(source_readFields d tys))Gamma)((d+LENGTH tys)-1-(d+i))=
    SOME(source_readAt(d+i)A)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_BLOCK_HOLE_INDEX] THEN
  SUBGOAL_THEN `i<LENGTH(tys:kexpr list)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_CONTEXT_LOOKUP_PREFIX;LENGTH_REVERSE;SOURCE_READ_FIELDS_LENGTH;SOURCE_LAST_INDEX_BOUND] THEN
  MP_TAC(SPECL[`source_readFields d tys`;`i:num`;`source_readAt(d+i)A`]SOURCE_LOOKUP_REVERSE_NTH) THEN
  REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_READ_FIELDS_NTH THEN ASM_REWRITE_TAC[]);;
let SOURCE_PREFIX_ANNOTATED_IOTA = prove
 (`!tys values S cval env phi d Gamma rho i A. LENGTH values=LENGTH tys /\
   ALL(source_iotaGood S cval env phi d Gamma rho)tys /\
   ALL(\A. source_gradedTy S cval env phi rho(source_readAt d A))tys /\ source_nthOption tys i=SOME A ==>
   source_iotaGood S cval env phi(d+LENGTH tys)
    (APPEND(REVERSE(source_readFields d tys))Gamma)(source_consValues values rho)(EFVar(d+i)A)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i<LENGTH(tys:kexpr list) /\ MEM A tys` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho A /\
    source_gradedTy S cval env phi rho(source_readAt d A)` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d A` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_IOTA_GOOD];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_IOTA_GOOD_ANNOTATED_LOOKUP THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_MONO THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[LE_ADD];
    MP_TAC(SPECL[`source_readFields d tys`;`values:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`A:kexpr`]SOURCE_IOTA_GOOD_PREFIX) THEN
    ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH];
    MATCH_MP_TAC SOURCE_READ_FIELDS_CONTEXT_LOOKUP THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`d:num`;`A:kexpr`;`values:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_HOLE_LIFT_GRADED) THEN ASM_REWRITE_TAC[]]);;
let source_prefix_hole_context_theorems=[
 "SOURCE_CONTEXT_LOOKUP_PREFIX",SOURCE_CONTEXT_LOOKUP_PREFIX;
 "SOURCE_READ_FIELDS_CONTEXT_LOOKUP",SOURCE_READ_FIELDS_CONTEXT_LOOKUP;
 "SOURCE_PREFIX_ANNOTATED_IOTA",SOURCE_PREFIX_ANNOTATED_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PREFIX HOLE CONTEXT VERIFIED] %s\n%!" name)source_prefix_hole_context_theorems;;
