(* Exact raw recursion test and capability/install records from BlockInstall. *)
open Con_leche;;
open Level_zeroness;;
open Source_declaration_checks;;
open Source_block_shape;;
let SOURCE_MENTIONS_ANY = new_recursive_definition expr_RECURSION
 `(!ns i. source_mentionsAny ns(EBVar i) <=> F) /\
  (!ns i ty. source_mentionsAny ns(EFVar i ty) <=> source_mentionsAny ns ty) /\
  (!ns u. source_mentionsAny ns(ESort u) <=> F) /\
  (!ns n us. source_mentionsAny ns(EConst n us) <=> MEM n ns) /\
  (!ns a b. source_mentionsAny ns(EApp a b) <=> source_mentionsAny ns a \/ source_mentionsAny ns b) /\
  (!ns a b. source_mentionsAny ns(ELam a b) <=> source_mentionsAny ns a \/ source_mentionsAny ns b) /\
  (!ns a b. source_mentionsAny ns(EForall a b) <=> source_mentionsAny ns a \/ source_mentionsAny ns b) /\
  (!ns a b c. source_mentionsAny ns(ELet a b c) <=> source_mentionsAny ns a \/ source_mentionsAny ns b \/ source_mentionsAny ns c) /\
  (!ns l. source_mentionsAny ns(ELit l) <=> F) /\
  (!ns n i e. source_mentionsAny ns(EProj n i e) <=> MEM n ns \/ source_mentionsAny ns e)`;;
let SOURCE_PI_DOMS_MENTION = new_recursive_definition expr_RECURSION
 `(!ns i. source_piDomsMentionAny ns(EBVar i) <=> F) /\
  (!ns i ty. source_piDomsMentionAny ns(EFVar i ty) <=> F) /\
  (!ns u. source_piDomsMentionAny ns(ESort u) <=> F) /\
  (!ns n us. source_piDomsMentionAny ns(EConst n us) <=> F) /\
  (!ns a b. source_piDomsMentionAny ns(EApp a b) <=> F) /\
  (!ns a b. source_piDomsMentionAny ns(ELam a b) <=> F) /\
  (!ns a b. source_piDomsMentionAny ns(EForall a b) <=> source_mentionsAny ns a \/ source_piDomsMentionAny ns b) /\
  (!ns a b c. source_piDomsMentionAny ns(ELet a b c) <=> F) /\
  (!ns l. source_piDomsMentionAny ns(ELit l) <=> F) /\
  (!ns n i e. source_piDomsMentionAny ns(EProj n i e) <=> F)`;;
let SOURCE_BLOCK_RAW_REC = new_definition
 `source_blockRawRec p <=> EX (\ms. EX (\c. source_piDomsMentionAny(source_memberNames p)(cv_type(FST c)))
    (source_ms_ctors ms))(source_bs_members p)`;;
let SOURCE_BLOCK_MEMBER_AT = new_definition
 `source_blockMemberAt p i=if i<LENGTH(source_bs_members p) then EL i(source_bs_members p) else source_defaultMember`;;
let SOURCE_BLOCK_CAPS = new_definition
 `source_blockCapsAt p i isRec=let ms=source_blockMemberAt p i in
  match source_ms_ctors ms with
  [c] -> MK_ind_caps (source_ms_nIdx ms=0 /\ ~source_bs_isProp p /\ ~isRec)
    (cv_name(FST c))(source_bs_nP p)(SND c)
    (source_ms_nIdx ms=0 /\ SND c=0 /\ ~isRec)(source_bs_nP p)
    (source_blockK p=1 /\ SND c=0 /\ source_bs_isProp p)
    (uc_zeroness(source_bs_resSort p))(source_memberNames p)(source_bs_nP p)[cv_name(FST c)]
  | cs -> MK_ind_caps F NAnon 0 0 F 0 F
    (uc_zeroness(source_bs_resSort p))(source_memberNames p)(source_bs_nP p)(MAP(\c. cv_name(FST c))cs)`;;
let SOURCE_CONS_BLOCK_INDS = new_recursive_definition list_RECURSION
 `(!p isRec i env. source_consBlockInds p isRec [] i env=env) /\
  (!cv rest p isRec i env. source_consBlockInds p isRec(CONS cv rest)i env=
   source_consBlockInds p isRec rest(SUC i)(MK_env(CONS(CIIndAll cv(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)))`;;
let SOURCE_CONS_SUM_CTORS = new_recursive_definition list_RECURSION
 `(!np env. source_consSumCtors np [] env=env) /\
  (!c rest np env. source_consSumCtors np(CONS c rest)env=
   source_consSumCtors np rest(MK_env(CONS(CICtor(FST c)np(SND c))(env_consts env))(env_tables env)))`;;
let SOURCE_CONS_BLOCK_CTORS = new_recursive_definition list_RECURSION
 `(!np env. source_consBlockCtors np [] env=env) /\
  (!cs rest np env. source_consBlockCtors np(CONS cs rest)env=source_consBlockCtors np rest(source_consSumCtors np cs env))`;;
let SOURCE_CONS_BLOCK_RECS_BARE = new_recursive_definition list_RECURSION
 `(!p i env. source_consBlockRecsBare p i [] env=env) /\
  (!q:constant_val#num. !rest p i env. source_consBlockRecsBare p i(CONS q rest)env=
   source_consBlockRecsBare p(SUC i)rest(MK_env(CONS(CIRec(FST q)(source_majorIdxAt p i)(source_rulePrefixAt p i)[])(env_consts env))(env_tables env)))`;;
let SOURCE_MENTIONS_ANY_EXACT = prove
 (`!e ns. source_mentionsAny ns e <=> ?n. MEM n ns /\ source_mentionsConst n e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_MENTIONS_ANY;SOURCE_MENTIONS_CONST] THEN MESON_TAC[]);;
let SOURCE_CONS_BLOCK_INDS_TABLES = prove
 (`!cvs p isRec i env. env_tables(source_consBlockInds p isRec cvs i env)=env_tables env`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;env_tables]);;
let SOURCE_CONS_SUM_CTORS_TABLES = prove
 (`!cs np env. env_tables(source_consSumCtors np cs env)=env_tables env`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_SUM_CTORS;env_tables]);;
let SOURCE_CONS_BLOCK_CTORS_TABLES = prove
 (`!cs np env. env_tables(source_consBlockCtors np cs env)=env_tables env`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS;SOURCE_CONS_SUM_CTORS_TABLES]);;
let SOURCE_CONS_BLOCK_RECS_TABLES = prove
 (`!rs p i env. env_tables(source_consBlockRecsBare p i rs env)=env_tables env`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_BARE;env_tables]);;
let SOURCE_CONS_BLOCK_INDS_LENGTH = prove
 (`!cvs p isRec i env. LENGTH(env_consts(source_consBlockInds p isRec cvs i env))=LENGTH cvs+LENGTH(env_consts env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;env_consts;LENGTH;ADD_CLAUSES]);;
let SOURCE_BLOCK_CAPS_COMMON = prove
 (`!p i isRec. caps_sortZ(source_blockCapsAt p i isRec)=uc_zeroness(source_bs_resSort p) /\
   caps_all(source_blockCapsAt p i isRec)=source_memberNames p /\
   caps_nparams(source_blockCapsAt p i isRec)=source_bs_nP p /\
   caps_ctors(source_blockCapsAt p i isRec)=MAP(\c. cv_name(FST c))(source_ms_ctors(source_blockMemberAt p i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_CAPS;LET_DEF;LET_END_DEF] THEN
  DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `c:constant_val#num` (X_CHOOSE_THEN `cs:(constant_val#num)list` SUBST1_TAC))
   (ISPEC `source_ms_ctors(source_blockMemberAt p i)`(cases "list")) THENL
   [REWRITE_TAC[caps_sortZ;caps_all;caps_nparams;caps_ctors;MAP];
    STRUCT_CASES_TAC(ISPEC `cs:(constant_val#num)list`(cases "list")) THEN
    REWRITE_TAC[caps_sortZ;caps_all;caps_nparams;caps_ctors;MAP]]);;
let source_block_metadata_theorems = [
 "SOURCE_MENTIONS_ANY_EXACT",SOURCE_MENTIONS_ANY_EXACT;
 "SOURCE_CONS_BLOCK_INDS_TABLES",SOURCE_CONS_BLOCK_INDS_TABLES;
 "SOURCE_CONS_SUM_CTORS_TABLES",SOURCE_CONS_SUM_CTORS_TABLES;
 "SOURCE_CONS_BLOCK_CTORS_TABLES",SOURCE_CONS_BLOCK_CTORS_TABLES;
 "SOURCE_CONS_BLOCK_RECS_TABLES",SOURCE_CONS_BLOCK_RECS_TABLES;
 "SOURCE_CONS_BLOCK_INDS_LENGTH",SOURCE_CONS_BLOCK_INDS_LENGTH;
 "SOURCE_BLOCK_CAPS_COMMON",SOURCE_BLOCK_CAPS_COMMON];;
let () = List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK METADATA VERIFIED] %s\n%!" name)source_block_metadata_theorems;;
