(* A concrete eliminator for positive-universe constructor fibres. The tag
   selects a minor value and projections recover the unchanged typed payload. *)
open Con_leche;;
open Set_model_taggedsum;;
open Source_injection_projection;;
let SOURCE_CASE_VALUE = new_definition
 `source_caseValue S (fss:(kexpr list)list) branch major=
   c_natFibre(st_core S)(\j. spine_apps S(branch j)
    (MAP(\i. st_proj S(SUC i)major)(source_indices(LENGTH(source_getDefault fss j[])))))
    (st_proj S 0 major)`;;
let SOURCE_NTH_DEFAULT_EXACT = prove
 (`!xs:A list. !j x d. source_nthOption xs j=SOME x ==> source_getDefault xs j d=x`,
  REWRITE_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_GET_DEFAULT] THEN MESON_TAC[]);;
let SOURCE_CASE_VALUE_INJECTION = prove
 (`!S fss branch w j fs xs. SetTheory S /\ ~(w=0) /\ source_nthOption fss j=SOME fs /\ LENGTH xs=LENGTH fs ==>
   source_caseValue S fss branch(source_injection S w j xs)=spine_apps S(branch j)xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_CASE_VALUE;SOURCE_INJECTION_TAG;C_NATFIBRE_VNAT;GSYM SET_THEORY] THEN
  SUBGOAL_THEN `source_getDefault(fss:(kexpr list)list)j[]=fs` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_DEFAULT_EXACT];ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `LENGTH(xs:V list)=LENGTH(fs:kexpr list)`)] THEN
  ASM_SIMP_TAC[SOURCE_INJECTION_PROJECTIONS]);;
let SOURCE_CASE_VALUE_TYPED = prove
 (`!S cval env phi w iw rho fss ess idx branch motive major.
   SetTheory S /\ ~(w=0) /\ st_mem S major(source_blockFibre S cval env phi w iw rho fss ess idx) /\
   (!j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx ==>
     st_mem S(spine_apps S(branch j)xs)(motive(source_injection S w j xs))) ==>
   st_mem S(source_caseValue S fss branch major)(motive major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `st_mem S major(source_blockFibre S cval env phi w iw rho fss ess idx)` THEN
  ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE_MEMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `LENGTH(xs:V list)=LENGTH(fs:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_caseValue S fss branch major=spine_apps S(branch j)xs` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CASE_VALUE_INJECTION THEN EXISTS_TAC `fs:kexpr list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`fs:kexpr list`;`xs:V list`]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_CASE_FUNCTION_TYPED = prove
 (`!S cval env phi w iw rho fss ess idx branch motive.
   SetTheory S /\ ~(w=0) /\
   (!j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx ==>
     st_mem S(spine_apps S(branch j)xs)(motive(source_injection S w j xs))) /\
   (!major. st_mem S major(source_blockFibre S cval env phi w iw rho fss ess idx) ==> st_IsTy S(motive major)) ==>
   st_mem S(st_lamV S(source_blockFibre S cval env phi w iw rho fss ess idx)(source_caseValue S fss branch))
    (st_piV S(source_blockFibre S cval env phi w iw rho fss ess idx)motive)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `major:V` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`w:num`;`iw:num`;`rho:num->V`;
    `fss:(kexpr list)list`;`ess:(kexpr list)list`;`idx:V`;`branch:num->V`;`motive:V->V`;`major:V`]SOURCE_CASE_VALUE_TYPED) THEN ASM_REWRITE_TAC[]);;
let SOURCE_CASE_FUNCTION_IOTA = prove
 (`!S cval env phi w iw rho fss ess idx branch j fs xs.
   SetTheory S /\ ~(w=0) /\ source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
   source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx ==>
   st_app S(st_lamV S(source_blockFibre S cval env phi w iw rho fss ess idx)(source_caseValue S fss branch))
    (source_injection S w j xs)=spine_apps S(branch j)xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S(source_injection S w j xs)(source_blockFibre S cval env phi w iw rho fss ess idx)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE_MEMBERS] THEN MAP_EVERY EXISTS_TAC[`j:num`;`fs:kexpr list`;`xs:V list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[ST_APP_LAMV_ALL] THEN MATCH_MP_TAC SOURCE_CASE_VALUE_INJECTION THEN
  EXISTS_TAC `fs:kexpr list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH]);;
let source_case_values_theorems=[
 "SOURCE_NTH_DEFAULT_EXACT",SOURCE_NTH_DEFAULT_EXACT;
 "SOURCE_CASE_VALUE_INJECTION",SOURCE_CASE_VALUE_INJECTION;
 "SOURCE_CASE_VALUE_TYPED",SOURCE_CASE_VALUE_TYPED;
 "SOURCE_CASE_FUNCTION_TYPED",SOURCE_CASE_FUNCTION_TYPED;
 "SOURCE_CASE_FUNCTION_IOTA",SOURCE_CASE_FUNCTION_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CASE VALUES VERIFIED] %s\n%!" name)source_case_values_theorems;;
