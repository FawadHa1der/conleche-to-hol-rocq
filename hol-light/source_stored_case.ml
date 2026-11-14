(* Concrete case branches use the RHS in the stored rule table, already
   applied to the exact common prefix. Out-of-range tags have a total default. *)
open Con_leche;;
open Source_fibre_eliminator;;
let SOURCE_STORED_BRANCH = new_definition
 `source_storedBranch S cval env phi rho prefix rules j=
   match source_nthOption rules j with NONE -> st_pt S
    | SOME rl -> spine_apps S(interp S cval env(source_readAt 0(rr_rhs rl))phi rho)prefix`;;
let SOURCE_STORED_BRANCH_VALUE = prove
 (`!S cval env phi rho prefix rules j rl. source_nthOption rules j=SOME rl ==>
   source_storedBranch S cval env phi rho prefix rules j=
    spine_apps S(interp S cval env(source_readAt 0(rr_rhs rl))phi rho)prefix`,
  SIMP_TAC[SOURCE_STORED_BRANCH]);;
let SOURCE_STORED_BRANCH_APPLICATION = prove
 (`!S cval env phi rho prefix rules j rl fields. source_nthOption rules j=SOME rl ==>
   spine_apps S(source_storedBranch S cval env phi rho prefix rules j)fields=
    spine_apps S(interp S cval env(source_readAt 0(rr_rhs rl))phi rho)(APPEND prefix fields)`,
  SIMP_TAC[SOURCE_STORED_BRANCH_VALUE;SPINE_APPS_APPEND]);;
let SOURCE_STORED_CASE_TYPED = prove
 (`!S cval env phi w iw retained fss ess idx rho prefix rules motive major.
   SetTheory S /\ st_mem S major(source_blockFibre S cval env phi w iw retained fss ess idx) /\
   (!j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi retained fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs retained)(source_getDefault ess j[])=idx ==>
     ?rl. source_nthOption rules j=SOME rl /\
       st_mem S(spine_apps S(interp S cval env(source_readAt 0(rr_rhs rl))phi rho)(APPEND prefix xs))
        (motive(source_injection S w j xs))) ==>
   st_mem S(source_fibreCase S cval env phi w iw retained fss ess idx
    (source_storedBranch S cval env phi rho prefix rules)major)(motive major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FIBRE_CASE_TYPED THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`fs:kexpr list`;`xs:V list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rl:rec_rule` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[SOURCE_STORED_BRANCH_APPLICATION]);;
let SOURCE_STORED_CASE_IOTA = prove
 (`!S cval env phi w iw retained fss ess idx rho prefix rules j fs xs rl.
   SetTheory S /\ source_nthOption fss j=SOME fs /\ source_nthOption rules j=SOME rl /\
   source_spineFit S cval env phi retained fs xs /\
   source_indexValue S cval env phi iw(source_consValues xs retained)(source_getDefault ess j[])=idx /\
   (w=0 ==> !x y.
     source_caseOutput S cval env phi iw retained fss ess idx(source_storedBranch S cval env phi rho prefix rules)x /\
     source_caseOutput S cval env phi iw retained fss ess idx(source_storedBranch S cval env phi rho prefix rules)y ==> x=y) ==>
   source_fibreCase S cval env phi w iw retained fss ess idx(source_storedBranch S cval env phi rho prefix rules)
    (source_injection S w j xs)=
    spine_apps S(interp S cval env(source_readAt 0(rr_rhs rl))phi rho)(APPEND prefix xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`w:num`;`iw:num`;
   `retained:num->V`;`fss:(kexpr list)list`;`ess:(kexpr list)list`;`idx:V`;
   `source_storedBranch S cval env phi rho prefix rules`;`j:num`;`fs:kexpr list`;`xs:V list`]SOURCE_FIBRE_CASE_IOTA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_SIMP_TAC[SOURCE_STORED_BRANCH_APPLICATION]]);;
let source_stored_case_theorems=[
 "SOURCE_STORED_BRANCH_VALUE",SOURCE_STORED_BRANCH_VALUE;
 "SOURCE_STORED_BRANCH_APPLICATION",SOURCE_STORED_BRANCH_APPLICATION;
 "SOURCE_STORED_CASE_TYPED",SOURCE_STORED_CASE_TYPED;
 "SOURCE_STORED_CASE_IOTA",SOURCE_STORED_CASE_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CASE VERIFIED] %s\n%!" name)source_stored_case_theorems;;
