(* Raw nonrecursion protects the field domains from member replacement.
   The constructor return head may name a newly installed member. *)
open Con_leche;;
open Source_resolution_domains;;
let SOURCE_DOMAINS_LEVELS_RESOLVED = prove
 (`!e support ks us. source_piDomainsResolved support(source_instantiateLevels ks us e) <=> source_piDomainsResolved support e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMAINS_RESOLVED;SOURCE_PI_BINDERS;SOURCE_INSTANTIATELEVELS;FST;ALL;SOURCE_RESOLVE_LEVELS] THEN MESON_TAC[]);;
let SOURCE_PHS_SUPPORTED_VARIABLES = prove
 (`!support n a. MEM a(source_nestPhs n) ==> ?i ty. a=EFVar i ty /\ source_constsResolve support ty`,
  REWRITE_TAC[SOURCE_NEST_PHS;MEM_MAP] THEN MESON_TAC[SOURCE_CONSTS_RESOLVE]);;
let SOURCE_CANON_DOMAINS_RESOLVES = prove
 (`!support e names us np b n. source_piDomainsResolved support e /\ ~source_piDomsMentionAny names e ==>
   source_piDomainsResolved support(source_replaceApps(source_nestCanonSub names us np)b n e)`,
  SIMP_TAC[SOURCE_PI_DOMAINS_RESOLVED;SOURCE_CANON_DOMAINS_UNCHANGED]);;
let SOURCE_REPLACE_DOMAINS_RESOLVES = prove
 (`!e support f. source_piDomainsResolved support e /\
   (!i v. f i=SOME v ==> source_constsResolve support v /\ ?j ty. v=EFVar j ty) ==>
   source_piDomainsResolved support(source_replaceFVars f e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMAINS_RESOLVED;SOURCE_PI_BINDERS;FST;ALL;SOURCE_REPLACE_FVARS] THENL
   [REPEAT STRIP_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `v:kexpr` ASSUME_TAC)(ISPEC `(f:num->kexpr option)a0`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_PI_BINDERS;FST;ALL] THEN ASM_MESON_TAC[SOURCE_PI_BINDERS;FST;ALL];
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SOURCE_REPLACE_FVARS_RESOLVES THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]]);;
let SOURCE_NONREC_CREST_DOMAINS_RESOLVES = prove
 (`!support names us ds holes ty crest. source_piDomainsResolved support ty /\ ~source_piDomsMentionAny names ty /\
   ALL(source_constsResolve support)(APPEND ds holes) /\ source_boundVariables(APPEND ds holes) /\
   source_nestCrest names us ds holes ty=SOME crest ==> source_piDomainsResolved support crest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CREST_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_REPLACE_DOMAINS_RESOLVES THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CANON_DOMAINS_RESOLVES THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_PHS_DOMAINS_RESOLVES THEN MAP_EVERY EXISTS_TAC[`source_nestPhs(LENGTH(ds:kexpr list))`;`ty:kexpr`] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_PHS_SUPPORTED_VARIABLES];
      MATCH_MP_TAC SOURCE_PI_DOMS_SPECIALIZE THEN MAP_EVERY EXISTS_TAC[`source_nestPhs(LENGTH(ds:kexpr list))`;`ty:kexpr`] THEN
      ASM_REWRITE_TAC[SOURCE_PHS_NO_MENTIONS]];
    MAP_EVERY X_GEN_TAC[`i:num`;`v:kexpr`] THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_KEY_MAP_RESOLVES];ASM_MESON_TAC[SOURCE_BOUND_KEY_IMAGES]]]);;
let SOURCE_BLOCK_NONREC_CREST_DOMAINS_RESOLVES = prove
 (`!support block ms cv nf us ds holes crest. ~source_blockRawRec block /\ MEM ms(source_bs_members block) /\
   MEM(cv,nf)(source_ms_ctors ms) /\ source_piDomainsResolved support(cv_type cv) /\
   ALL(source_constsResolve support)(APPEND ds holes) /\ source_boundVariables(APPEND ds holes) /\
   source_nestCrest(source_memberNames block)us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
   source_piDomainsResolved support crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NONREC_CREST_DOMAINS_RESOLVES THEN
  MAP_EVERY EXISTS_TAC[`source_memberNames block`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
    `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`] THEN
  ASM_REWRITE_TAC[SOURCE_DOMAINS_LEVELS_RESOLVED;SOURCE_PI_DOMS_LEVELS] THEN ASM_MESON_TAC[SOURCE_NONREC_CTOR_DOMAINS]);;
let source_resolution_domain_crest_theorems=[
 "SOURCE_DOMAINS_LEVELS_RESOLVED",SOURCE_DOMAINS_LEVELS_RESOLVED;
 "SOURCE_PHS_SUPPORTED_VARIABLES",SOURCE_PHS_SUPPORTED_VARIABLES;
 "SOURCE_CANON_DOMAINS_RESOLVES",SOURCE_CANON_DOMAINS_RESOLVES;
 "SOURCE_REPLACE_DOMAINS_RESOLVES",SOURCE_REPLACE_DOMAINS_RESOLVES;
 "SOURCE_NONREC_CREST_DOMAINS_RESOLVES",SOURCE_NONREC_CREST_DOMAINS_RESOLVES;
 "SOURCE_BLOCK_NONREC_CREST_DOMAINS_RESOLVES",SOURCE_BLOCK_NONREC_CREST_DOMAINS_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION DOMAIN CREST VERIFIED] %s\n%!" name)source_resolution_domain_crest_theorems;;
