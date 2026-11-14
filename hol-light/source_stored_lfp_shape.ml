(* Finite table shape is a constructed syntactic companion.  It supplies
   the reverse direction from an actual constructor name to its normalized
   field row, which does not follow from a one-way domain-reading witness. *)
open Con_leche;;
open Source_stored_lfp_ctor_domains;;
let SOURCE_LFP_TABLE_SHAPE = new_definition
 `source_lfpTableShape D <=> source_nameNodup(source_lfpNames D) /\
   (!m. m<source_lfpMembers D ==>
    LENGTH(source_lfpFields D m)=LENGTH(source_lfpCtorNames D m) /\
    LENGTH(source_lfpResults D m)=LENGTH(source_lfpCtorNames D m))`;;
let SOURCE_LFP_SHAPE_COVERAGE = new_definition
 `source_lfpShapeCoverage blocks <=> !D. MEM D blocks ==> source_lfpTableShape D`;;
let SOURCE_LFP_SHAPE_EMPTY = prove
 (`source_lfpShapeCoverage []`,REWRITE_TAC[SOURCE_LFP_SHAPE_COVERAGE;MEM]);;
let SOURCE_LFP_SHAPE_APPEND = prove
 (`!blocks D. source_lfpShapeCoverage blocks /\ source_lfpTableShape D ==>
   source_lfpShapeCoverage(APPEND blocks[D])`,
  REWRITE_TAC[SOURCE_LFP_SHAPE_COVERAGE;MEM_APPEND;MEM] THEN MESON_TAC[]);;
let SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN = prove
 (`!S D env m j n. source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
   m<source_lfpMembers D /\ source_nthOption(source_lfpCtorNames D m)j=SOME n ==>
   ?fs cv nf. source_nthOption(source_lfpFields D m)j=SOME fs /\ cv_name cv=n /\
    Env_find env n=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\ source_lfpCtorDomain S D m j cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j<LENGTH(source_lfpFields D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_TABLE_SHAPE;SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_lfpFields D m)j=SOME(EL j(source_lfpFields D m))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpConstructorDomains S D env` THEN REWRITE_TAC[SOURCE_LFP_CONSTRUCTOR_DOMAINS] THEN
  DISCH_THEN(MP_TAC o SPECL[`m:num`;`j:num`;`EL j(source_lfpFields D m)`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`EL j(source_lfpFields D m)`;`cv:constant_val`;`nf:num`] THEN
  ASM_MESON_TAC[injectivity "option"]);;
let source_stored_lfp_shape_theorems=[
 "SOURCE_LFP_SHAPE_EMPTY",SOURCE_LFP_SHAPE_EMPTY;
 "SOURCE_LFP_SHAPE_APPEND",SOURCE_LFP_SHAPE_APPEND;
 "SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN",SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED LFP SHAPE VERIFIED] %s\n%!" name)source_stored_lfp_shape_theorems;;
