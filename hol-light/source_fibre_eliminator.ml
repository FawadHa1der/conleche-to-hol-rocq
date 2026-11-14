(* One concrete dependent eliminator for both graded constructor fibres.
   Proof erasure requires branch agreement for computation, while ordinary
   fibres recover the unique tag and the exact normalized payload. *)
open Con_leche;;
open Source_case_erased;;
let SOURCE_FIBRE_CASE = new_definition
 `source_fibreCase S cval env phi w iw rho fss ess idx branch major=
   if w=0 then source_erasedCaseValue S cval env phi iw rho fss ess idx branch
   else source_caseValue S fss branch major`;;
let SOURCE_FIBRE_CASE_TYPED = prove
 (`!S cval env phi w iw rho fss ess idx branch motive major.
   SetTheory S /\ st_mem S major(source_blockFibre S cval env phi w iw rho fss ess idx) /\
   (!j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx ==>
     st_mem S(spine_apps S(branch j)xs)(motive(source_injection S w j xs))) ==>
   st_mem S(source_fibreCase S cval env phi w iw rho fss ess idx branch major)(motive major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIBRE_CASE] THEN ASM_CASES_TAC `w=0` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`iw:num`;`rho:num->V`;
     `fss:(kexpr list)list`;`ess:(kexpr list)list`;`idx:V`;`branch:num->V`;`motive:V->V`;`major:V`]SOURCE_ERASED_CASE_TYPED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[SOURCE_INJECTION]];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`w:num`;`iw:num`;`rho:num->V`;
     `fss:(kexpr list)list`;`ess:(kexpr list)list`;`idx:V`;`branch:num->V`;`motive:V->V`;`major:V`]SOURCE_CASE_VALUE_TYPED) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_FIBRE_CASE_IOTA = prove
 (`!S cval env phi w iw rho fss ess idx branch j fs xs.
   SetTheory S /\ source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
   source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx /\
   (w=0 ==> !x y. source_caseOutput S cval env phi iw rho fss ess idx branch x /\
     source_caseOutput S cval env phi iw rho fss ess idx branch y ==> x=y) ==>
   source_fibreCase S cval env phi w iw rho fss ess idx branch(source_injection S w j xs)=spine_apps S(branch j)xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIBRE_CASE] THEN ASM_CASES_TAC `w=0` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC SOURCE_ERASED_CASE_UNIQUE THEN CONJ_TAC THENL
     [REWRITE_TAC[SOURCE_CASE_OUTPUT] THEN MAP_EVERY EXISTS_TAC[`j:num`;`fs:kexpr list`;`xs:V list`] THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    MATCH_MP_TAC SOURCE_CASE_VALUE_INJECTION THEN EXISTS_TAC `fs:kexpr list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH]]);;
let SOURCE_FIBRE_ELIMINATOR_TYPED = prove
 (`!S cval env phi w iw rho fss ess idx branch motive.
   SetTheory S /\
   (!j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx ==>
     st_mem S(spine_apps S(branch j)xs)(motive(source_injection S w j xs))) /\
   (!major. st_mem S major(source_blockFibre S cval env phi w iw rho fss ess idx) ==> st_IsTy S(motive major)) ==>
   st_mem S(st_lamV S(source_blockFibre S cval env phi w iw rho fss ess idx)
     (source_fibreCase S cval env phi w iw rho fss ess idx branch))
    (st_piV S(source_blockFibre S cval env phi w iw rho fss ess idx)motive)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `major:V` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`w:num`;`iw:num`;`rho:num->V`;
    `fss:(kexpr list)list`;`ess:(kexpr list)list`;`idx:V`;`branch:num->V`;`motive:V->V`;`major:V`]SOURCE_FIBRE_CASE_TYPED) THEN ASM_REWRITE_TAC[]);;
let SOURCE_FIBRE_ELIMINATOR_IOTA = prove
 (`!S cval env phi w iw rho fss ess idx branch j fs xs.
   SetTheory S /\ source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi rho fs xs /\
   source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess j[])=idx /\
   (w=0 ==> !x y. source_caseOutput S cval env phi iw rho fss ess idx branch x /\
     source_caseOutput S cval env phi iw rho fss ess idx branch y ==> x=y) ==>
   st_app S(st_lamV S(source_blockFibre S cval env phi w iw rho fss ess idx)
     (source_fibreCase S cval env phi w iw rho fss ess idx branch))
    (source_injection S w j xs)=spine_apps S(branch j)xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S(source_injection S w j xs)(source_blockFibre S cval env phi w iw rho fss ess idx)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE_MEMBERS] THEN MAP_EVERY EXISTS_TAC[`j:num`;`fs:kexpr list`;`xs:V list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[ST_APP_LAMV_ALL] THEN MATCH_MP_TAC SOURCE_FIBRE_CASE_IOTA THEN
  EXISTS_TAC `fs:kexpr list` THEN ASM_REWRITE_TAC[]);;
let source_fibre_eliminator_theorems=[
 "SOURCE_FIBRE_CASE_TYPED",SOURCE_FIBRE_CASE_TYPED;
 "SOURCE_FIBRE_CASE_IOTA",SOURCE_FIBRE_CASE_IOTA;
 "SOURCE_FIBRE_ELIMINATOR_TYPED",SOURCE_FIBRE_ELIMINATOR_TYPED;
 "SOURCE_FIBRE_ELIMINATOR_IOTA",SOURCE_FIBRE_ELIMINATOR_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FIBRE ELIMINATOR VERIFIED] %s\n%!" name)source_fibre_eliminator_theorems;;
