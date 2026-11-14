(* Small elimination into Prop makes all erased minor results identical.
   This discharges branch agreement directly from their graded membership. *)
open Con_leche;;
open Source_case_erased;;
let SOURCE_CASE_OUTPUT_POINT = prove
 (`!S cval env phi iw rho fss ess idx branch A z.
   SetTheory S /\ st_mem S A(st_univ S 0) /\
   (!j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx ==>
     st_mem S(spine_apps S(branch j)xs)A) /\
   source_caseOutput S cval env phi iw rho fss ess idx branch z ==> z=st_pt S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CASE_OUTPUT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S z A` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ASM_MESON_TAC[ST_MEM_UNIV_ZERO]]);;
let SOURCE_CASE_OUTPUT_PROOF_UNIQUE = prove
 (`!S cval env phi iw rho fss ess idx branch A.
   SetTheory S /\ st_mem S A(st_univ S 0) /\
   (!j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx ==>
     st_mem S(spine_apps S(branch j)xs)A) ==>
   !x y. source_caseOutput S cval env phi iw rho fss ess idx branch x /\
     source_caseOutput S cval env phi iw rho fss ess idx branch y ==> x=y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY(fun z ->
   MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`iw:num`;`rho:num->V`;
    `fss:(kexpr list)list`;`ess:(kexpr list)list`;`idx:V`;`branch:num->V`;`A:V`;z]SOURCE_CASE_OUTPUT_POINT) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC)[`x:V`;`y:V`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_ERASED_CASE_PROOF_IOTA = prove
 (`!S cval env phi iw rho fss ess idx branch A j fs xs.
   SetTheory S /\ st_mem S A(st_univ S 0) /\
   (!j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx ==>
     st_mem S(spine_apps S(branch j)xs)A) /\
   source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
   source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx ==>
   source_erasedCaseValue S cval env phi iw rho fss ess idx branch=spine_apps S(branch j)xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ERASED_CASE_UNIQUE THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_CASE_OUTPUT] THEN MAP_EVERY EXISTS_TAC[`j:num`;`fs:kexpr list`;`xs:V list`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CASE_OUTPUT_PROOF_UNIQUE THEN EXISTS_TAC `A:V` THEN ASM_REWRITE_TAC[]]);;
let source_case_proofs_theorems=[
 "SOURCE_CASE_OUTPUT_POINT",SOURCE_CASE_OUTPUT_POINT;
 "SOURCE_CASE_OUTPUT_PROOF_UNIQUE",SOURCE_CASE_OUTPUT_PROOF_UNIQUE;
 "SOURCE_ERASED_CASE_PROOF_IOTA",SOURCE_ERASED_CASE_PROOF_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CASE PROOFS VERIFIED] %s\n%!" name)source_case_proofs_theorems;;
