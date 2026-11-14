(* Closed raw constructor fields depend only on their parameter prefix.
   Additional generated motives/minors below that prefix are irrelevant. *)
open Con_leche;;
open Source_field_parameter_syntax;;
open Source_value_install;;
let SOURCE_PUSH_AGREE_BELOW = prove
 (`!n rho rho' x. (!i. i<n ==> rho i=rho' i) ==>
   !i. i<SUC n ==> vpush x rho i=vpush x rho' i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[vpush;LT_SUC]);;
let SOURCE_CONS_AGREE_BELOW = prove
 (`!xs n rho rho'. (!i. i<n ==> rho i=rho' i) ==>
   !i. i<n+LENGTH xs ==> source_consValues xs rho i=source_consValues xs rho' i`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`SUC n`;`vpush(h:V)(rho:num->V)`;`vpush(h:V)(rho':num->V)`]) THEN
  ANTS_TAC THENL [MATCH_MP_TAC SOURCE_PUSH_AGREE_BELOW THEN ASM_REWRITE_TAC[];
   REWRITE_TAC[SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES]]);;
let SOURCE_RAW_FIELDS_AGREE = prove
 (`!fs n S cval env phi rho rho'. source_rawTelescopeBounds 0 n fs /\
   (!i. i<n ==> rho i=rho' i) ==>
   !xs. source_spineFit S cval env phi rho fs xs <=> source_spineFit S cval env phi rho' fs xs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_SPINE_FIT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RAW_TELESCOPE_BOUNDS;LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env h phi rho=interp S cval env h phi rho'` ASSUME_TAC THENL
   [MATCH_MP_TAC INTERP_CLOSED THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_CLOSED_BOUND_LEGACY THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `xs:V list` THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_SPINE_FIT] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`SUC n`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`vpush(a0:V)(rho:num->V)`;`vpush(a0:V)(rho':num->V)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_PUSH_AGREE_BELOW THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `a1:V list`) THEN MESON_TAC[]]);;
let SOURCE_RAW_FIELDS_BASE = prove
 (`!fs params S cval env phi rho rho'. source_rawTelescopeBounds 0(LENGTH params)fs ==>
   !xs. source_spineFit S cval env phi(source_consValues params rho)fs xs <=>
        source_spineFit S cval env phi(source_consValues params rho')fs xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_RAW_FIELDS_AGREE THEN
  EXISTS_TAC `LENGTH(params:V list)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`params:V list`;`0`;`rho:num->V`;`rho':num->V`]SOURCE_CONS_AGREE_BELOW) THEN
  REWRITE_TAC[LT;ADD_CLAUSES]);;
let source_raw_field_base_theorems=[
 "SOURCE_PUSH_AGREE_BELOW",SOURCE_PUSH_AGREE_BELOW;
 "SOURCE_CONS_AGREE_BELOW",SOURCE_CONS_AGREE_BELOW;
 "SOURCE_RAW_FIELDS_AGREE",SOURCE_RAW_FIELDS_AGREE;
 "SOURCE_RAW_FIELDS_BASE",SOURCE_RAW_FIELDS_BASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RAW FIELD BASE VERIFIED] %s\n%!" name)source_raw_field_base_theorems;;
