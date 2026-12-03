(* The executed K53 comparison preserves the exact argument telescope
   opened by ihParts, even though its final named leaf is rewritten. *)
open Con_leche;;
open Source_field_instantiation;;
open Source_renamed_telescope;;
open Source_erased_domains;;
let SOURCE_MK_PIS_PREFIX_DOMAINS = prove
 (`!xs fs body tail. LENGTH xs<=LENGTH fs ==>
   source_targetPiDomsWith xs(source_mkPis fs body)=
   source_targetPiDomsWith xs(source_mkPis fs tail)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH];
    POP_ASSUM(LABEL_TAC "prefix_IH")] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `fs:kexpr list`(cases "list")) THEN
  REWRITE_TAC[LENGTH;LE_SUC;LE;NOT_SUC;SOURCE_MK_PIS;SOURCE_TARGET_PI_DOMS_WITH;SOURCE_INST_MK_PIS] THEN
  DISCH_TAC THEN AP_TERM_TAC THEN
  REMOVE_THEN "prefix_IH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_INST_FIELDS_LENGTH]);;
let SOURCE_K53_ARGUMENT_DOMAINS = prove
 (`!k walked tele leaf field tail d ys result.
   source_stripPis k walked=SOME(tele,leaf) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele tail) /\
   source_openPisAtFvars k walked d=SOME(ys,result) ==>
   ?ds. source_targetPiDomsWith ys field=SOME ds /\
    MAP source_eraseFVarTys ds=MAP source_eraseFVarTys(MAP source_fvarTypeD ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(tele:kexpr list)=k /\ source_mkPis tele leaf=walked` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ys:kexpr list)=k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_targetPiDomsWith ys(source_mkPis tele tail)=SOME(MAP source_fvarTypeD ys)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ys:kexpr list`;`tele:kexpr list`;`tail:kexpr`;`leaf:kexpr`]SOURCE_MK_PIS_PREFIX_DOMAINS) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SOURCE_OPEN_PIS_DOMAINS THEN MAP_EVERY EXISTS_TAC[`k:num`;`d:num`;`result:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`ys:kexpr list`;`ys:kexpr list`;`source_mkPis tele tail`;`field:kexpr`;`MAP source_fvarTypeD ys`]
    SOURCE_TARGET_DOMAINS_ERASED_EQ) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_k53_argument_domains_theorems=[
 "SOURCE_MK_PIS_PREFIX_DOMAINS",SOURCE_MK_PIS_PREFIX_DOMAINS;
 "SOURCE_K53_ARGUMENT_DOMAINS",SOURCE_K53_ARGUMENT_DOMAINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K53 ARGUMENT DOMAINS VERIFIED] %s\n%!" name)source_k53_argument_domains_theorems;;
