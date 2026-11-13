(* Successful former installation cannot impersonate a literal constructor:
   its normalized result is a sort, while each guarded constructor result is
   syntactically a constant application. Retained signatures supply the other
   literal dependencies in the prior environment. *)
open Con_leche;;
open Source_literal_checked;;
let SOURCE_PI_RESULT_MK_PIS = prove
 (`!ds e. source_piResult(source_mkPis ds e)=source_piResult e`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_PI_RESULT]);;
let SOURCE_ACCEPTED_FORMER_RESULT_SORT = prove
 (`!r env p isRec out cvs p1 cv. source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ MEM cv cvs ==>
   ?s. source_piResult(cv_type cv)=ESort s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`cv:constant_val`]SOURCE_BLOCK_MEMBER_SORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`source_bs_nP p`;`ms:source_member_shape`;`cv:constant_val`;`source_formerSort cv`]SOURCE_BLOCK_TELE_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `source_formerSort cv` THEN
  UNDISCH_TAC `source_mkPis ds(ESort(source_formerSort cv))=cv_type cv` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_PI_RESULT_MK_PIS;SOURCE_PI_RESULT]);;
let SOURCE_ACCEPTED_NONSORT_LOOKUP_OLD = prove
 (`!r env p isRec out cvs p1 n ci. source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   Env_find out n=SOME ci /\ (!u. ~(source_piResult(cv_type(toConstantVal ci))=ESort u)) ==> Env_find env n=SOME ci`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  ASM_CASES_TAC `MEM(n:kname)(MAP cv_name cvs)` THENL
   [SUBGOAL_THEN `?cv caps. MEM cv cvs /\ Env_find out n=SOME(CIIndAll cv caps)`
     (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)) THENL
     [ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_PRESENT];ALL_TAC] THEN
    SUBGOAL_THEN `ci=CIIndAll cv caps` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_RESULT_SORT;toConstantVal];
    ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_OTHER]]);;
let SOURCE_ACCEPTED_MONO_NONSORT_OLD = prove
 (`!r env p isRec out cvs p1 n ty. source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_monoDecl out n ty /\ (!u. ~(source_piResult ty=ESort u)) ==> source_resolved env n`,
  REWRITE_TAC[SOURCE_MONO_DECL;SOURCE_RESOLVED] THEN MESON_TAC[SOURCE_ACCEPTED_NONSORT_LOOKUP_OLD;distinctness "option"]);;
let SOURCE_ACCEPTED_POLY_NONSORT_OLD = prove
 (`!r env p isRec out cvs p1 n ty. source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_polyDecl out n ty /\ (!p u. ~(source_piResult(ty p)=ESort u)) ==> source_resolved env n`,
  REWRITE_TAC[SOURCE_POLY_DECL;SOURCE_RESOLVED] THEN MESON_TAC[SOURCE_ACCEPTED_NONSORT_LOOKUP_OLD;distinctness "option"]);;
let SOURCE_STORED_MONO_TYPE_RESOLVED = prove
 (`!support env n ty. source_storedResolved support env /\ source_monoDecl env n ty ==> source_constsResolve support ty`,
  REWRITE_TAC[SOURCE_MONO_DECL] THEN MESON_TAC[SOURCE_STORED_RESOLVED_LOOKUP;SOURCE_INFO_RESOLVED]);;
let SOURCE_STORED_POLY_TYPE_RESOLVED = prove
 (`!support env n ty. source_storedResolved support env /\ source_polyDecl env n ty ==> ?p. source_constsResolve support(ty p)`,
  REWRITE_TAC[SOURCE_POLY_DECL] THEN MESON_TAC[SOURCE_STORED_RESOLVED_LOOKUP;SOURCE_INFO_RESOLVED]);;
let SOURCE_FORMER_NAT_GUARD_PRIOR = prove
 (`!r env p isRec out cvs p1 n. source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_natLitSupported out ==> source_constsResolve env(ELit(LitNat n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_storedResolved env out` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_STORED_RESOLVED];ALL_TAC] THEN
  SUBGOAL_THEN `source_monoDecl out natZeroName(EConst natName []) /\
    source_monoDecl out natSuccName(EForall(EConst natName [])(EConst natName []))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARD];ALL_TAC] THEN
  SUBGOAL_THEN `source_resolved env natZeroName /\ source_resolved env natSuccName` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_ACCEPTED_MONO_NONSORT_OLD THENL
     [MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`EConst natName []`];
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`EForall(EConst natName [])(EConst natName [])`]] THEN
    ASM_REWRITE_TAC[SOURCE_PI_RESULT;distinctness "kexpr"];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve env(EConst natName [])` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_MONO_TYPE_RESOLVED];
    ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_LITERAL_NAMES;ALL] THEN MESON_TAC[]]);;
let source_literal_formers_theorems=[
 "SOURCE_PI_RESULT_MK_PIS",SOURCE_PI_RESULT_MK_PIS;
 "SOURCE_ACCEPTED_FORMER_RESULT_SORT",SOURCE_ACCEPTED_FORMER_RESULT_SORT;
 "SOURCE_ACCEPTED_NONSORT_LOOKUP_OLD",SOURCE_ACCEPTED_NONSORT_LOOKUP_OLD;
 "SOURCE_ACCEPTED_MONO_NONSORT_OLD",SOURCE_ACCEPTED_MONO_NONSORT_OLD;
 "SOURCE_ACCEPTED_POLY_NONSORT_OLD",SOURCE_ACCEPTED_POLY_NONSORT_OLD;
 "SOURCE_STORED_MONO_TYPE_RESOLVED",SOURCE_STORED_MONO_TYPE_RESOLVED;
 "SOURCE_STORED_POLY_TYPE_RESOLVED",SOURCE_STORED_POLY_TYPE_RESOLVED;
 "SOURCE_FORMER_NAT_GUARD_PRIOR",SOURCE_FORMER_NAT_GUARD_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE LITERAL FORMERS VERIFIED] %s\n%!" name)source_literal_formers_theorems;;
