(* Eta lookup evidence persists through exact former/constructor stores and
   is installed for generated rules using their actual pre-install lookup. *)
open Con_leche;;
open Source_resolution_eta_guards;;
let SOURCE_INFO_NONREC_ETA = prove
 (`(!support cv caps. source_infoEtaGuard support(CIIndAll cv caps)) /\
   (!support cv np nf. source_infoEtaGuard support(CICtor cv np nf)) /\
   (!support cv value hint. source_infoEtaGuard support(CIDefn cv value hint)) /\
   (!support cv. source_infoEtaGuard support(CIAxiom cv)) /\
   (!support cv. source_infoEtaGuard support(CIThm cv))`,
  REWRITE_TAC[SOURCE_INFO_ETA_GUARD;distinctness "constant_info"]);;
let SOURCE_FORMERS_STORED_ETA = prove
 (`!cvs support env p isRec i. source_storedEtaGuards support env ==>
   source_storedEtaGuards support(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_INDS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_STORED_ETA_CONS THEN ASM_REWRITE_TAC[SOURCE_INFO_NONREC_ETA]);;
let SOURCE_SUM_CTORS_STORED_ETA = prove
 (`!cs support env np. source_storedEtaGuards support env ==> source_storedEtaGuards support(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_STORED_ETA_CONS THEN ASM_REWRITE_TAC[SOURCE_INFO_NONREC_ETA]);;
let SOURCE_BLOCK_CTORS_STORED_ETA = prove
 (`!css support env np. source_storedEtaGuards support env ==> source_storedEtaGuards support(source_consBlockCtors np css env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS] THEN ASM_MESON_TAC[SOURCE_SUM_CTORS_STORED_ETA]);;
let SOURCE_TGT_RULES_ETA_GROW = prove
 (`!base support cv rp m rhss. source_lookupGrowth base support ==>
   ALL(source_ruleEtaGuard support)(source_tgtStoredRules(Env_find base)cv rp m rhss)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`base:kenv`;`cv:constant_val`;`rp:num`;`m:source_target_major`;`rhss:kexpr list`]SOURCE_TGT_RULES_ETA_GUARDS) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_RULE_ETA_GROW]);;
let SOURCE_RECS_STORED_ETA = prove
 (`!rows base support env p i. source_lookupGrowth base support /\ source_storedEtaGuards support env ==>
   source_storedEtaGuards support(source_consBlockRecsT(Env_find base)p i rows env)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_STORED_ETA_CONS THEN
  ASM_REWRITE_TAC[SOURCE_INFO_REC_ETA] THEN ASM_MESON_TAC[SOURCE_TGT_RULES_ETA_GROW]);;
let SOURCE_ACCEPTED_FORMERS_STORED_ETA = prove
 (`!r env p isRec out cvs p1. source_storedEtaGuards env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   source_storedEtaGuards out out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_STORED_ETA_GROW THEN EXISTS_TAC `env:kenv` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_LOOKUP_GROWTH];
    SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ASM_MESON_TAC[SOURCE_FORMERS_STORED_ETA]]]);;
let SOURCE_ACCEPTED_CTORS_STORED_ETA = prove
 (`!r env0 env p members q np. source_storedEtaGuards env env /\ source_checkBlockCtors r env0 env p members=INR q ==>
   source_storedEtaGuards(source_consBlockCtors np(FST q)env)(source_consBlockCtors np(FST q)env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_STORED_ETA_GROW THEN EXISTS_TAC `env:kenv` THEN
  ASM_MESON_TAC[SOURCE_ACCEPTED_CTORS_LOOKUP_GROWTH;SOURCE_BLOCK_CTORS_STORED_ETA]);;
let SOURCE_GEN_REC_STORED_ETA = prove
 (`!r env p nested params tbl rd ms cvs block out i. source_storedEtaGuards env env /\
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   source_storedEtaGuards(source_consBlockRecsT(Env_find env)p i out env)(source_consBlockRecsT(Env_find env)p i out env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RECS_STORED_ETA THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_GEN_REC_LOOKUP_GROWTH];MATCH_MP_TAC SOURCE_STORED_ETA_GROW THEN EXISTS_TAC `env:kenv` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_GEN_REC_LOOKUP_GROWTH]]);;
let SOURCE_STORED_ETA_SAME_CONSTS = prove
 (`!support env out. env_consts env=env_consts out ==> (source_storedEtaGuards support env <=> source_storedEtaGuards support out)`,
  REWRITE_TAC[SOURCE_STORED_ETA_GUARDS] THEN MESON_TAC[]);;
let SOURCE_SELF_ETA_SAME_CONSTS = prove
 (`!env out. env_consts env=env_consts out ==> (source_storedEtaGuards env env <=> source_storedEtaGuards out out)`,
  MESON_TAC[SOURCE_LOOKUP_GROWTH_SAME_CONSTS;SOURCE_STORED_ETA_SAME_CONSTS;SOURCE_STORED_ETA_GROW]);;
let SOURCE_FULL_ETA_SET_CONSTS = prove
 (`!env fe. source_storedEtaGuards(source_flattenEnv(source_fullSetConsts(env_consts env)fe))
   (source_flattenEnv(source_fullSetConsts(env_consts env)fe)) <=> source_storedEtaGuards env env`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_SELF_ETA_SAME_CONSTS THEN REWRITE_TAC[SOURCE_FLATTEN_SET_CONSTS;env_consts]);;
let source_resolution_eta_store_theorems=[
 "SOURCE_INFO_NONREC_ETA",SOURCE_INFO_NONREC_ETA;
 "SOURCE_FORMERS_STORED_ETA",SOURCE_FORMERS_STORED_ETA;
 "SOURCE_SUM_CTORS_STORED_ETA",SOURCE_SUM_CTORS_STORED_ETA;
 "SOURCE_BLOCK_CTORS_STORED_ETA",SOURCE_BLOCK_CTORS_STORED_ETA;
 "SOURCE_TGT_RULES_ETA_GROW",SOURCE_TGT_RULES_ETA_GROW;
 "SOURCE_RECS_STORED_ETA",SOURCE_RECS_STORED_ETA;
 "SOURCE_ACCEPTED_FORMERS_STORED_ETA",SOURCE_ACCEPTED_FORMERS_STORED_ETA;
 "SOURCE_ACCEPTED_CTORS_STORED_ETA",SOURCE_ACCEPTED_CTORS_STORED_ETA;
 "SOURCE_GEN_REC_STORED_ETA",SOURCE_GEN_REC_STORED_ETA;
 "SOURCE_STORED_ETA_SAME_CONSTS",SOURCE_STORED_ETA_SAME_CONSTS;
 "SOURCE_SELF_ETA_SAME_CONSTS",SOURCE_SELF_ETA_SAME_CONSTS;
 "SOURCE_FULL_ETA_SET_CONSTS",SOURCE_FULL_ETA_SET_CONSTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION ETA STORE VERIFIED] %s\n%!" name)source_resolution_eta_store_theorems;;
