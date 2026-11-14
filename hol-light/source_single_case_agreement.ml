(* A single constructor with a unique fitting payload supplies branch
   agreement for erased case computation, including large result universes. *)
open Con_leche;;
open Source_case_erased;;
open Source_proof_fields;;
let SOURCE_NTH_SINGLETON = prove
 (`!x:A. !j y. source_nthOption[x]j=SOME y <=> j=0 /\ y=x`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_CONS;SOURCE_NTH_OPTION;LENGTH;LT;NOT_SUC;distinctness "option";injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_SINGLE_CASE_OUTPUT = prove
 (`!S cval env phi iw rho fs ess idx branch z.
   source_caseOutput S cval env phi iw rho[fs]ess idx branch z <=>
   ?xs. source_spineFit S cval env phi rho fs xs /\
    source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess 0[])=idx /\
    z=spine_apps S(branch 0)xs`,
  REWRITE_TAC[SOURCE_CASE_OUTPUT;SOURCE_NTH_SINGLETON] THEN MESON_TAC[]);;
let SOURCE_SINGLE_CASE_OUTPUT_UNIQUE = prove
 (`!S cval env phi iw rho fs ess idx branch.
   (!xs ys. source_spineFit S cval env phi rho fs xs /\ source_spineFit S cval env phi rho fs ys ==> xs=ys) ==>
   !x y. source_caseOutput S cval env phi iw rho[fs]ess idx branch x /\
     source_caseOutput S cval env phi iw rho[fs]ess idx branch y ==> x=y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_SINGLE_CASE_OUTPUT] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC)(X_CHOOSE_THEN `ys:V list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `xs:V list=ys` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ASM_REWRITE_TAC[]]);;
let SOURCE_PROOF_SINGLE_CASE_AGREEMENT = prove
 (`!S cval env phi iw rho fs ess idx branch.
   SetTheory S /\ source_proofFields S cval env phi rho fs ==>
   !x y. source_caseOutput S cval env phi iw rho[fs]ess idx branch x /\
     source_caseOutput S cval env phi iw rho[fs]ess idx branch y ==> x=y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_SINGLE_CASE_OUTPUT_UNIQUE THEN
  ASM_MESON_TAC[SOURCE_PROOF_FIELDS_UNIQUE]);;
let source_single_case_agreement_theorems=[
 "SOURCE_NTH_SINGLETON",SOURCE_NTH_SINGLETON;
 "SOURCE_SINGLE_CASE_OUTPUT",SOURCE_SINGLE_CASE_OUTPUT;
 "SOURCE_SINGLE_CASE_OUTPUT_UNIQUE",SOURCE_SINGLE_CASE_OUTPUT_UNIQUE;
 "SOURCE_PROOF_SINGLE_CASE_AGREEMENT",SOURCE_PROOF_SINGLE_CASE_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SINGLE CASE AGREEMENT VERIFIED] %s\n%!" name)source_single_case_agreement_theorems;;
