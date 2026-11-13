(* Prior stored constructor types force selected parent heads to remain old.
   Consequently temporary formers cannot change a preexisting recursor's
   support obligations, including its structure-eta constructor. *)
open Con_leche;;
open Source_resolution_positivity;;
let SOURCE_RESOLVE_PI_RESULT = prove
 (`!e support. source_constsResolve support e ==> source_constsResolve support(source_piResult e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_RESULT;SOURCE_CONSTS_RESOLVE] THEN MESON_TAC[]);;
let SOURCE_RESOLVED_CTOR_HEAD = prove
 (`!support cv tn us. source_constsResolve support(cv_type cv) /\ getAppFn(source_piResult(cv_type cv))=EConst tn us ==>
   source_resolved support tn`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve support(getAppFn(source_piResult(cv_type cv)))` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVE_HEAD THEN MATCH_MP_TAC SOURCE_RESOLVE_PI_RESULT THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE]]);;
let SOURCE_FORMERS_REC_OLD = prove
 (`!cvs p isRec i env n cv mi rp rules.
   Env_find(source_consBlockInds p isRec cvs i env)n=SOME(CIRec cv mi rp rules) ==>
   ~MEM n(MAP cv_name cvs) /\ Env_find env n=SOME(CIRec cv mi rp rules)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `~MEM(n:kname)(MAP cv_name cvs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_PRESENT;injectivity "option";distinctness "constant_info"];
    ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_OTHER]]);;
let SOURCE_ACCEPTED_FORMERS_RESOLVED_LOOKUP = prove
 (`!r env p isRec out cvs p1 n. source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_resolved env n ==>
   Env_find out n=Env_find env n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~MEM(n:kname)(MAP cv_name cvs)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `Env_find env(cv_name cv)=NONE` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_INDS_MEMBER;SOURCE_BLOCK_FORMER_CHECKED;SOURCE_CHECK_CONSTANT_RUN];
      ASM_MESON_TAC[SOURCE_RESOLVED]];ALL_TAC] THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_OTHER]]);;
let SOURCE_ACCEPTED_FORMERS_INSTALLED_HEADS = prove
 (`!r env p isRec out cvs p1. source_storedResolved env env /\ source_resolutionInstalledHeads env env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==> source_resolutionInstalledHeads env out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RESOLUTION_INSTALLED_HEADS;SOURCE_RESOLUTION_HEADS] THEN
  MAP_EVERY X_GEN_TAC[`c:kname`;`cv:constant_val`;`mI:num`;`rP:num`;`rules:rec_rule list`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`rl:rec_rule`;`cvj:constant_val`;`np:num`;`nf:num`;`tn:kname`;`us:klevel list`;`cvT:constant_val`;`caps:ind_caps`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env c=SOME(CIRec cv mI rP rules)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FORMERS_REC_OLD];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env(rr_ctor rl)=SOME(CICtor cvj np nf)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FORMERS_CTOR_OLD];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve env(cv_type cvj)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_RESOLVED_LOOKUP;SOURCE_INFO_RESOLVED;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_resolved env tn` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RESOLVED_CTOR_HEAD];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env tn=SOME(CIIndAll cvT caps)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RESOLVED_LOOKUP];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_RESOLUTION_INSTALLED_HEADS;SOURCE_RESOLUTION_HEADS]);;
let SOURCE_ACCEPTED_FORMERS_NONRESERVED = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   ALL(\cv. ~MEM(cv_name cv)source_reservedBasisNames)cvs`,
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_BLOCK_INDS_MEMBER;SOURCE_BLOCK_FORMER_CHECKED;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_ACCEPTED_FORMERS_RESOLUTION_STORED = prove
 (`!S cval env r p isRec out cvs p1. source_storedResolved env env /\ source_resolutionProjections env env /\
   source_resolutionInstalledHeads env env /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==> source_resolutionStored env out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_resolutionTypes env out /\ source_resolutionValues env out /\ source_resolutionRules env out /\
   source_resolutionProjections env out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RESOLUTION_SERVICES];ALL_TAC] THEN
  SUBGOAL_THEN `source_resolutionInstalledHeads env out` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_INSTALLED_HEADS];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_RESOLUTION_STORED] THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FORMERS_NATIVE_RESOLUTION THEN MAP_EVERY EXISTS_TAC[`S:st_ops`;`cval:kname->(kname->num)->V`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_NONRESERVED]);;
let SOURCE_ACCEPTED_FORMERS_RESOLVING_KNOT = prove
 (`!S cval env r p isRec out cvs p1 mode fuel. source_storedResolved env env /\ source_resolutionProjections env env /\
   source_resolutionInstalledHeads env env /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==> source_resolutionCalls env out(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_ACCEPTED_FORMERS_RESOLUTION_STORED;SOURCE_RESOLUTION_KNOT]);;
let source_resolution_formers_theorems=[
 "SOURCE_RESOLVE_PI_RESULT",SOURCE_RESOLVE_PI_RESULT;
 "SOURCE_RESOLVED_CTOR_HEAD",SOURCE_RESOLVED_CTOR_HEAD;
 "SOURCE_FORMERS_REC_OLD",SOURCE_FORMERS_REC_OLD;
 "SOURCE_ACCEPTED_FORMERS_RESOLVED_LOOKUP",SOURCE_ACCEPTED_FORMERS_RESOLVED_LOOKUP;
 "SOURCE_ACCEPTED_FORMERS_INSTALLED_HEADS",SOURCE_ACCEPTED_FORMERS_INSTALLED_HEADS;
 "SOURCE_ACCEPTED_FORMERS_NONRESERVED",SOURCE_ACCEPTED_FORMERS_NONRESERVED;
 "SOURCE_ACCEPTED_FORMERS_RESOLUTION_STORED",SOURCE_ACCEPTED_FORMERS_RESOLUTION_STORED;
 "SOURCE_ACCEPTED_FORMERS_RESOLVING_KNOT",SOURCE_ACCEPTED_FORMERS_RESOLVING_KNOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION FORMERS VERIFIED] %s\n%!" name)source_resolution_formers_theorems;;
