(* Strict fibres compute directly. Prop-valued stored branches compute by
   their checked membership, deriving the erased output agreement. *)
open Con_leche;;
open Source_stored_case;;
open Source_case_proofs;;
let SOURCE_STORED_CASE_PROOF_AGREEMENT = prove
 (`!S cval env phi iw retained fss ess idx rho prefix rules A.
   SetTheory S /\ st_mem S A(st_univ S 0) /\
   (!j fs xs. source_nthOption fss j=SOME fs /\ source_spineFit S cval env phi retained fs xs /\
     source_indexValue S cval env phi iw(source_consValues xs retained)(source_getDefault ess j[])=idx ==>
     ?rl. source_nthOption rules j=SOME rl /\
       st_mem S(spine_apps S(interp S cval env(source_readAt 0(rr_rhs rl))phi rho)(APPEND prefix xs))A) ==>
   !x y. source_caseOutput S cval env phi iw retained fss ess idx(source_storedBranch S cval env phi rho prefix rules)x /\
     source_caseOutput S cval env phi iw retained fss ess idx(source_storedBranch S cval env phi rho prefix rules)y ==> x=y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CASE_OUTPUT_PROOF_UNIQUE THEN
  EXISTS_TAC `A:V` THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`fs:kexpr list`;`xs:V list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rl:rec_rule` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[SOURCE_STORED_BRANCH_APPLICATION]);;
let SOURCE_STORED_CASE_PROOF_IOTA = prove
 (`!S cval env phi iw retained fss ess idx rho prefix rules A j fs xs rl.
   SetTheory S /\ st_mem S A(st_univ S 0) /\
   (!k gs ys. source_nthOption fss k=SOME gs /\ source_spineFit S cval env phi retained gs ys /\
     source_indexValue S cval env phi iw(source_consValues ys retained)(source_getDefault ess k[])=idx ==>
     ?r. source_nthOption rules k=SOME r /\
       st_mem S(spine_apps S(interp S cval env(source_readAt 0(rr_rhs r))phi rho)(APPEND prefix ys))A) /\
   source_nthOption fss j=SOME fs /\ source_nthOption rules j=SOME rl /\
   source_spineFit S cval env phi retained fs xs /\
   source_indexValue S cval env phi iw(source_consValues xs retained)(source_getDefault ess j[])=idx ==>
   source_fibreCase S cval env phi 0 iw retained fss ess idx(source_storedBranch S cval env phi rho prefix rules)
     (source_injection S 0 j xs)=
    spine_apps S(interp S cval env(source_readAt 0(rr_rhs rl))phi rho)(APPEND prefix xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_STORED_CASE_IOTA THEN
  EXISTS_TAC `fs:kexpr list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_STORED_CASE_PROOF_AGREEMENT THEN EXISTS_TAC `A:V` THEN ASM_REWRITE_TAC[]);;
let SOURCE_STORED_CASE_STRICT_IOTA = prove
 (`!S cval env phi w iw retained fss ess idx rho prefix rules j fs xs rl.
   SetTheory S /\ ~(w=0) /\ source_nthOption fss j=SOME fs /\ source_nthOption rules j=SOME rl /\
   source_spineFit S cval env phi retained fs xs /\
   source_indexValue S cval env phi iw(source_consValues xs retained)(source_getDefault ess j[])=idx ==>
   source_fibreCase S cval env phi w iw retained fss ess idx(source_storedBranch S cval env phi rho prefix rules)
     (source_injection S w j xs)=
    spine_apps S(interp S cval env(source_readAt 0(rr_rhs rl))phi rho)(APPEND prefix xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_STORED_CASE_IOTA THEN
  EXISTS_TAC `fs:kexpr list` THEN ASM_REWRITE_TAC[]);;
let source_stored_case_computation_theorems=[
 "SOURCE_STORED_CASE_PROOF_AGREEMENT",SOURCE_STORED_CASE_PROOF_AGREEMENT;
 "SOURCE_STORED_CASE_PROOF_IOTA",SOURCE_STORED_CASE_PROOF_IOTA;
 "SOURCE_STORED_CASE_STRICT_IOTA",SOURCE_STORED_CASE_STRICT_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CASE COMPUTATION VERIFIED] %s\n%!" name)source_stored_case_computation_theorems;;
