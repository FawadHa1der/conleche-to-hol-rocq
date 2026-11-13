(* Raw nonrecursion excludes new named constants from domains, but does not
   exclude literal dependencies. Keep that independent obligation explicit. *)
open Con_leche;;
open Source_resolution_domain_crest;;
let SOURCE_LITERALS_RESOLVED = new_recursive_definition expr_RECURSION
 `(!env i. source_literalsResolved env(EBVar i) <=> T) /\
  (!env i ty. source_literalsResolved env(EFVar i ty) <=> source_literalsResolved env ty) /\
  (!env u. source_literalsResolved env(ESort u) <=> T) /\
  (!env n us. source_literalsResolved env(EConst n us) <=> T) /\
  (!env a b. source_literalsResolved env(EApp a b) <=> source_literalsResolved env a /\ source_literalsResolved env b) /\
  (!env a b. source_literalsResolved env(ELam a b) <=> source_literalsResolved env a /\ source_literalsResolved env b) /\
  (!env a b. source_literalsResolved env(EForall a b) <=> source_literalsResolved env a /\ source_literalsResolved env b) /\
  (!env a b c. source_literalsResolved env(ELet a b c) <=> source_literalsResolved env a /\ source_literalsResolved env b /\ source_literalsResolved env c) /\
  (!env l. source_literalsResolved env(ELit l) <=> ALL(source_resolved env)(source_literalNames l)) /\
  (!env n i e. source_literalsResolved env(EProj n i e) <=> source_literalsResolved env e)`;;
let SOURCE_RAW_LITERAL_SUPPORT = prove
 (`!e env. source_constsResolve env e ==> source_literalsResolved env e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_LITERALS_RESOLVED] THEN MESON_TAC[]);;
let SOURCE_RAW_SUPPORT_PULLBACK = prove
 (`!e env out names. source_constsResolve out e /\ ~source_mentionsAny names e /\ source_literalsResolved env e /\
   (!n. ~MEM n names /\ source_resolved out n ==> source_resolved env n) ==> source_constsResolve env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_LITERALS_RESOLVED;SOURCE_MENTIONS_ANY;DE_MORGAN_THM] THEN MESON_TAC[]);;
let SOURCE_RAW_DOMAINS_RESOLVED = prove
 (`!e env. source_constsResolve env e ==> source_piDomainsResolved env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMAINS_RESOLVED;SOURCE_PI_BINDERS;FST;ALL;SOURCE_CONSTS_RESOLVE] THEN MESON_TAC[]);;
let SOURCE_DOMAINS_SUPPORT_PULLBACK = prove
 (`!e env out names. source_constsResolve out e /\ ~source_piDomsMentionAny names e /\
   ALL(source_literalsResolved env)(FST(source_piBinders e)) /\
   (!n. ~MEM n names /\ source_resolved out n ==> source_resolved env n) ==> source_piDomainsResolved env e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_constsResolve out)(FST(source_piBinders e))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RAW_DOMAINS_RESOLVED;SOURCE_PI_DOMAINS_RESOLVED];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_PI_DOMS_ABSENT;GSYM ALL_MEM]) THEN
  REWRITE_TAC[SOURCE_PI_DOMAINS_RESOLVED;GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_RAW_SUPPORT_PULLBACK]);;
let SOURCE_ACCEPTED_FORMERS_OUTSIDE = prove
 (`!r env p isRec out cvs p1 n. source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   ~MEM n(source_memberNames p1) ==> Env_find out n=Env_find env n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP cv_name cvs=source_memberNames p1 /\ out=source_consBlockInds p1 isRec cvs 0 env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES;SOURCE_BLOCK_INDS_RUN];ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_OTHER]]);;
let SOURCE_CHECKED_NONREC_DOMAINS_RESOLVED = prove
 (`!r env p isRec out cvs p1 rc cv ms nf.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ ~source_blockRawRec p1 /\
   MEM ms(source_bs_members p1) /\ MEM(cv,nf)(source_ms_ctors ms) /\ source_checkConstantVal rc out cv=INR T /\
   ALL(source_literalsResolved env)(FST(source_piBinders(cv_type cv))) ==> source_piDomainsResolved env(cv_type cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DOMAINS_SUPPORT_PULLBACK THEN
  MAP_EVERY EXISTS_TAC[`out:kenv`;`source_memberNames p1`] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN];ASM_MESON_TAC[SOURCE_NONREC_CTOR_DOMAINS];
    REWRITE_TAC[SOURCE_RESOLVED] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_OUTSIDE]]);;
let source_resolution_pullback_theorems=[
 "SOURCE_RAW_LITERAL_SUPPORT",SOURCE_RAW_LITERAL_SUPPORT;
 "SOURCE_RAW_SUPPORT_PULLBACK",SOURCE_RAW_SUPPORT_PULLBACK;
 "SOURCE_RAW_DOMAINS_RESOLVED",SOURCE_RAW_DOMAINS_RESOLVED;
 "SOURCE_DOMAINS_SUPPORT_PULLBACK",SOURCE_DOMAINS_SUPPORT_PULLBACK;
 "SOURCE_ACCEPTED_FORMERS_OUTSIDE",SOURCE_ACCEPTED_FORMERS_OUTSIDE;
 "SOURCE_CHECKED_NONREC_DOMAINS_RESOLVED",SOURCE_CHECKED_NONREC_DOMAINS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION PULLBACK VERIFIED] %s\n%!" name)source_resolution_pullback_theorems;;
