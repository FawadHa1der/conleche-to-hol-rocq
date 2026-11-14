(* A concrete choice of minor result for a proof-valued constructor fibre.
   Typing needs an inhabited fibre; every iota equation additionally needs
   agreement of the erased branches, to be derived from source elimination guards. *)
open Con_leche;;
open Source_case_values;;
let SOURCE_CASE_OUTPUT = new_definition
 `source_caseOutput S cval env phi iw rho fss ess idx branch z <=>
   ?j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
    source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx /\
    z=spine_apps S(branch j)xs`;;
let SOURCE_ERASED_CASE_VALUE = new_definition
 `source_erasedCaseValue S cval env phi iw rho fss ess idx branch=
   @z. source_caseOutput S cval env phi iw rho fss ess idx branch z`;;
let SOURCE_CASE_OUTPUT_EXISTS = prove
 (`!S cval env phi w iw rho fss ess idx branch major.
   SetTheory S /\ st_mem S major(source_blockFibre S cval env phi w iw rho fss ess idx) ==>
   ?z. source_caseOutput S cval env phi iw rho fss ess idx branch z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `st_mem S major(source_blockFibre S cval env phi w iw rho fss ess idx)` THEN
  ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE_MEMBERS] THEN REWRITE_TAC[SOURCE_CASE_OUTPUT] THEN MESON_TAC[]);;
let SOURCE_ERASED_CASE_SELECTED = prove
 (`!S cval env phi iw rho fss ess idx branch.
   (?z. source_caseOutput S cval env phi iw rho fss ess idx branch z) ==>
   source_caseOutput S cval env phi iw rho fss ess idx branch
    (source_erasedCaseValue S cval env phi iw rho fss ess idx branch)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ERASED_CASE_VALUE] THEN DISCH_THEN(ACCEPT_TAC o SELECT_RULE));;
let SOURCE_ERASED_CASE_TYPED = prove
 (`!S cval env phi iw rho fss ess idx branch motive major.
   SetTheory S /\ st_mem S major(source_blockFibre S cval env phi 0 iw rho fss ess idx) /\
   (!j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx ==>
     st_mem S(spine_apps S(branch j)xs)(motive(st_pt S))) ==>
   st_mem S(source_erasedCaseValue S cval env phi iw rho fss ess idx branch)(motive major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `major=st_pt S` ASSUME_TAC THENL
   [UNDISCH_TAC `st_mem S major(source_blockFibre S cval env phi 0 iw rho fss ess idx)` THEN
    ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE_MEMBERS;SOURCE_INJECTION] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?z. source_caseOutput S cval env phi iw rho fss ess idx branch z` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`0`;`iw:num`;`rho:num->V`;
      `fss:(kexpr list)list`;`ess:(kexpr list)list`;`idx:V`;`branch:num->V`;`major:V`]SOURCE_CASE_OUTPUT_EXISTS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`iw:num`;`rho:num->V`;
    `fss:(kexpr list)list`;`ess:(kexpr list)list`;`idx:V`;`branch:num->V`]SOURCE_ERASED_CASE_SELECTED) THEN
  ASM_REWRITE_TAC[SOURCE_CASE_OUTPUT] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`fs:kexpr list`;`xs:V list`]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_ERASED_CASE_UNIQUE = prove
 (`!S cval env phi iw rho fss ess idx branch z.
   source_caseOutput S cval env phi iw rho fss ess idx branch z /\
   (!x y. source_caseOutput S cval env phi iw rho fss ess idx branch x /\
     source_caseOutput S cval env phi iw rho fss ess idx branch y ==> x=y) ==>
   source_erasedCaseValue S cval env phi iw rho fss ess idx branch=z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_caseOutput S cval env phi iw rho fss ess idx branch
    (source_erasedCaseValue S cval env phi iw rho fss ess idx branch)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ERASED_CASE_SELECTED THEN EXISTS_TAC `z:V` THEN ASM_REWRITE_TAC[];ASM_MESON_TAC[]]);;
let source_case_erased_theorems=[
 "SOURCE_CASE_OUTPUT_EXISTS",SOURCE_CASE_OUTPUT_EXISTS;
 "SOURCE_ERASED_CASE_SELECTED",SOURCE_ERASED_CASE_SELECTED;
 "SOURCE_ERASED_CASE_TYPED",SOURCE_ERASED_CASE_TYPED;
 "SOURCE_ERASED_CASE_UNIQUE",SOURCE_ERASED_CASE_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CASE ERASED VERIFIED] %s\n%!" name)source_case_erased_theorems;;
