(* The source's raw nonrecursion flag yields actual constructor-domain
   absence, preserved by level instantiation and canonical app replacement. *)
open Con_leche;;
open Source_block_metadata;;
open Source_nest_context;;
let SOURCE_FIND_INDEX_ABSENT = prove
 (`!names c. ~MEM c names ==> source_findIndex c names=NONE`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;SOURCE_FIND_INDEX;DE_MORGAN_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_PH_APP_MENTION = prove
 (`!n b e c us names. source_phApp b e n=SOME(c,us) /\ MEM c names ==> source_mentionsAny names e`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PH_APP;distinctness "option";injectivity "option";PAIR_EQ;SOURCE_MENTIONS_ANY] THENL
   [MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `a1:kexpr`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_MENTIONS_ANY;distinctness "option"] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_CANON_APPHOLE_ABSENT = prove
 (`!e names us np b n. ~source_mentionsAny names e ==> source_appHole(source_nestCanonSub names us np)b n e=NONE`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_APP_HOLE] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a:kname#klevel list` ASSUME_TAC)(ISPEC `source_phApp b e n`(cases "option")) THEN ASM_REWRITE_TAC[SOURCE_OPTION_BIND] THEN
  SUBGOAL_THEN `~MEM(FST(a:kname#klevel list))names` ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`b:num`;`e:kexpr`;`FST(a:kname#klevel list)`;`SND(a:kname#klevel list)`;`names:kname list`]SOURCE_PH_APP_MENTION) THEN ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_NEST_CANON_SUB;SOURCE_FIND_INDEX_ABSENT;SOURCE_OPTION_MAP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;
let SOURCE_CANON_REPLACE_ABSENT = prove
 (`!e names us np b n. ~source_mentionsAny names e ==>
   source_replaceApps(source_nestCanonSub names us np)b n e=e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_MENTIONS_ANY;DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_REPLACE_APPS;SOURCE_CANON_APPHOLE_ABSENT;SOURCE_MENTIONS_ANY] THEN ASM_MESON_TAC[]);;
let SOURCE_MENTION_LEVELS = prove
 (`!e names ks us. source_mentionsAny names(source_instantiateLevels ks us e) <=> source_mentionsAny names e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_MENTIONS_ANY;SOURCE_INSTANTIATELEVELS] THEN MESON_TAC[]);;
let SOURCE_PI_DOMS_LEVELS = prove
 (`!e names ks us. source_piDomsMentionAny names(source_instantiateLevels ks us e) <=> source_piDomsMentionAny names e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMS_MENTION;SOURCE_INSTANTIATELEVELS;SOURCE_MENTION_LEVELS] THEN MESON_TAC[]);;
let SOURCE_NONREC_CTOR_DOMAINS = prove
 (`!p ms cv nf. ~source_blockRawRec p /\ MEM ms(source_bs_members p) /\ MEM(cv,nf)(source_ms_ctors ms) ==>
   ~source_piDomsMentionAny(source_memberNames p)(cv_type cv)`,
  REWRITE_TAC[SOURCE_BLOCK_RAW_REC;GSYM EX_MEM] THEN MESON_TAC[FST]);;
let SOURCE_PI_DOMS_ABSENT = prove
 (`!e names. ~source_piDomsMentionAny names e <=> ALL(\a. ~source_mentionsAny names a)(FST(source_piBinders e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMS_MENTION;SOURCE_PI_BINDERS;FST;ALL;DE_MORGAN_THM] THEN MESON_TAC[]);;
let source_nonrecursive_syntax_theorems=[
 "SOURCE_FIND_INDEX_ABSENT",SOURCE_FIND_INDEX_ABSENT;
 "SOURCE_PH_APP_MENTION",SOURCE_PH_APP_MENTION;
 "SOURCE_CANON_APPHOLE_ABSENT",SOURCE_CANON_APPHOLE_ABSENT;
 "SOURCE_CANON_REPLACE_ABSENT",SOURCE_CANON_REPLACE_ABSENT;
 "SOURCE_MENTION_LEVELS",SOURCE_MENTION_LEVELS;
 "SOURCE_PI_DOMS_LEVELS",SOURCE_PI_DOMS_LEVELS;
 "SOURCE_NONREC_CTOR_DOMAINS",SOURCE_NONREC_CTOR_DOMAINS;
 "SOURCE_PI_DOMS_ABSENT",SOURCE_PI_DOMS_ABSENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE SYNTAX VERIFIED] %s\n%!" name)source_nonrecursive_syntax_theorems;;
