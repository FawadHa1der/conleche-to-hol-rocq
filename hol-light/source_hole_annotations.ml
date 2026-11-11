(* Exact indexed entries of the source member-hole construction. *)
open Con_leche;;
open Source_syntax;;
open Source_nest_syntax;;
open Source_nest_context;;
let SOURCE_OPTION_MAPM_SOME = prove
 (`!xs:A list. !f:A->B option. !ys. source_optionMapM f xs=SOME ys <=> MAP f xs=MAP SOME ys`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP_M;SOURCE_OPTION_BIND_SOME;SOURCE_OPTION_MAP_SOME;
    MAP;injectivity "option";CONS_11;distinctness "list"] THEN MESON_TAC[]);;
let SOURCE_OPTION_MAPM_LENGTH = prove
 (`!xs:A list. !f:A->B option. !ys. source_optionMapM f xs=SOME ys ==> LENGTH ys=LENGTH xs`,
  REWRITE_TAC[SOURCE_OPTION_MAPM_SOME] THEN MESON_TAC[LENGTH_MAP]);;
let SOURCE_OPTION_MAPM_EL = prove
 (`!xs:A list. !f:A->B option. !ys i. source_optionMapM f xs=SOME ys /\ i<LENGTH xs ==>
   f(EL i xs)=SOME(EL i ys)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ys:B list)=LENGTH(xs:A list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPTION_MAPM_LENGTH];ALL_TAC] THEN
  MP_TAC(AP_TERM `\zs:(B option)list. EL i zs`
    (MATCH_MP (fst(EQ_IMP_RULE(ISPECL[`xs:A list`;`f:A->B option`;`ys:B list`] SOURCE_OPTION_MAPM_SOME)))
      (ASSUME `source_optionMapM(f:A->B option)xs=SOME ys`))) THEN
  ASM_SIMP_TAC[EL_MAP]);;
let SOURCE_HOLE_ANNOTATION = prove
 (`!ctx hs m. source_nestHoles ctx=SOME hs /\ m<LENGTH(source_ctxNames ctx) ==>
   ?cv caps ty. source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)=SOME(CIIndAll cv caps) /\
   source_instPisWith(source_ctxParams ctx)(cv_type cv)=SOME ty /\
   source_nthOption hs m=SOME(EFVar(source_ctxNumParams ctx+m)ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(hs:kexpr list)=LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_HOLES;SOURCE_OPTION_MAPM_LENGTH;LENGTH_LIST_OF_SEQ];ALL_TAC] THEN
  MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(source_ctxNames ctx))`;
    `\m. match source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon) with
     SOME(CIIndAll cv caps) -> source_optionMap(EFVar(source_ctxNumParams ctx+m))(source_instPisWith(source_ctxParams ctx)(cv_type cv))
     | _ -> NONE`;`hs:kexpr list`;`m:num`] SOURCE_OPTION_MAPM_EL) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_NEST_HOLES;LENGTH_LIST_OF_SEQ] THEN
  ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
  STRUCT_CASES_TAC(ISPEC `source_ctxFind ctx(source_getDefault(source_ctxNames ctx)m NAnon)`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN
  STRUCT_CASES_TAC(ISPEC `a:constant_info`(cases "constant_info")) THEN
  REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC[`a0:constant_val`;`a1:ind_caps`;`ty:kexpr`] THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[]);;
let source_hole_annotations_theorems = [
 "SOURCE_OPTION_MAPM_SOME",SOURCE_OPTION_MAPM_SOME;
 "SOURCE_OPTION_MAPM_LENGTH",SOURCE_OPTION_MAPM_LENGTH;
 "SOURCE_OPTION_MAPM_EL",SOURCE_OPTION_MAPM_EL;
 "SOURCE_HOLE_ANNOTATION",SOURCE_HOLE_ANNOTATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE HOLE ANNOTATIONS VERIFIED] %s\n%!" name)source_hole_annotations_theorems;;
