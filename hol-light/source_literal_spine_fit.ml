(* A semantic fit of the literal Pi prefix is exactly membership in each
   raw dependent parameter domain, independently of the final result. *)
open Con_leche;;
open Source_iota_fit;;
open Source_hole_spines;;
open Source_block_shape;;
let SOURCE_MK_PIS_TELE_ARITY = prove
 (`!fs body. source_teleArity(LENGTH fs)(source_mkPis fs body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;SOURCE_MK_PIS;SOURCE_TELE_ARITY]);;
let SOURCE_TELEFIT_LITERAL_SPINE = prove
 (`!fs S cval env phi rho xs body rest. LENGTH xs=LENGTH fs /\
   teleFit S cval env phi rho(source_mkPis fs body)xs rest ==>
   source_spineFit S cval env phi rho fs xs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH;LENGTH_EQ_NIL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_SPINE_FIT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;NOT_SUC;SUC_INJ;SOURCE_MK_PIS;SOURCE_TELEFIT_PI_EQ;SOURCE_SPINE_FIT_CONS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC[`body:kexpr`;`rest:V`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_IOTA_FIT_LITERAL_SPINE = prove
 (`!S cval env phi d rho args fs body.
   LENGTH args=LENGTH fs /\ source_fvarRange(source_mkPis fs body)=0 /\
   source_frame d(source_mkPis fs body) /\ ALL(source_frame d)args /\
   source_iotaFit args S cval env phi d rho(source_mkPis fs body) ==>
   source_spineFit S cval env phi rho fs(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?rest. teleFit S cval env phi rho(source_readAt d(source_mkPis fs body))
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rest`
   (X_CHOOSE_TAC `rest:V`) THENL
   [MATCH_MP_TAC SOURCE_IOTA_FIT_TELEFIT THEN ASM_REWRITE_TAC[SOURCE_MK_PIS_TELE_ARITY];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_TELEFIT_LITERAL_SPINE THEN MAP_EVERY EXISTS_TAC[`body:kexpr`;`rest:V`] THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN
  UNDISCH_TAC `teleFit S cval env phi rho(source_readAt d(source_mkPis fs body))
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)(args:kexpr list))rest` THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS]);;
let source_literal_spine_fit_theorems=[
 "SOURCE_MK_PIS_TELE_ARITY",SOURCE_MK_PIS_TELE_ARITY;
 "SOURCE_TELEFIT_LITERAL_SPINE",SOURCE_TELEFIT_LITERAL_SPINE;
 "SOURCE_IOTA_FIT_LITERAL_SPINE",SOURCE_IOTA_FIT_LITERAL_SPINE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE LITERAL SPINE FIT VERIFIED] %s\n%!" name)source_literal_spine_fit_theorems;;
