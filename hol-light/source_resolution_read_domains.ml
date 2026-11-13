(* Support of the actual stored field carrier depends only on Pi domains.
   Its final new member head is not interpreted as a field domain. *)
open Con_leche;;
open Source_resolution_context;;
let SOURCE_DOMAINS_ABSTRACT_RESOLVES = prove
 (`!e support i k. source_piDomainsResolved support e ==> source_piDomainsResolved support(source_abstract1 i k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMAINS_RESOLVED;SOURCE_PI_BINDERS;FST;ALL;SOURCE_ABSTRACT1] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PI_BINDERS;FST;ALL]) THEN ASM_MESON_TAC[SOURCE_RESOLVE_ABSTRACT]);;
let SOURCE_DOMAINS_CLOSE_RESOLVES = prove
 (`!e support d k. source_piDomainsResolved support e ==> source_piDomainsResolved support(source_closeN d k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMAINS_RESOLVED;SOURCE_PI_BINDERS;FST;ALL;SOURCE_CLOSEN] THEN ASM_MESON_TAC[SOURCE_RESOLVE_CLOSE]);;
let SOURCE_CLOSE_TELESCOPE_DOMAINS_RESOLVES = prove
 (`!fs support hi body. ALL(source_constsResolve support)fs /\ source_piDomainsResolved support body ==>
   source_piDomainsResolved support(source_closeTelescope fs hi body)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLOSE_TELESCOPE;SOURCE_PI_DOMAINS_RESOLVED_PARTS;ALL] THEN
  ASM_MESON_TAC[SOURCE_DOMAINS_ABSTRACT_RESOLVES]);;
let SOURCE_RES_HEAD_DOMAINS_RESOLVED = prove
 (`!support e. source_nestResHead e ==> source_piDomainsResolved support e`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_RES_HEAD;getAppFn;SOURCE_PI_DOMAINS_RESOLVED;SOURCE_PI_BINDERS;FST;ALL]);;
let SOURCE_STRIP_PIS_DOMAINS_RESOLVES = prove
 (`!n e support fs body. source_piDomainsResolved support e /\ source_stripPis n e=SOME(fs,body) ==>
   ALL(source_constsResolve support)fs`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_STRIP_PIS;injectivity "option";PAIR_EQ] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_STRIP_PIS;distinctness "option";SOURCE_PI_DOMAINS_RESOLVED_PARTS;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)(FST(q:kexpr list#kexpr))` ASSUME_TAC THENL
   [ASM_MESON_TAC[PAIR];RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[ALL]]);;
let SOURCE_READ_CTOR_DOMAINS_RESOLVES = prove
 (`!support d n e. source_piDomainsResolved support e ==> ALL(source_constsResolve support)(source_readCtorFields d n e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_READ_CTOR_FIELDS;SOURCE_READ_CTOR_PARTS] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `parts:kexpr list#kexpr` ASSUME_TAC)(ISPEC `source_stripPis n(source_readAt d e)`(cases "option")) THEN
  ASM_REWRITE_TAC[FST;ALL] THEN ASM_MESON_TAC[SOURCE_READ_AT;SOURCE_DOMAINS_CLOSE_RESOLVES;SOURCE_STRIP_PIS_DOMAINS_RESOLVES;PAIR]);;
let SOURCE_NONREC_CTOR_FIELDS_RESOLVES = prove
 (`!support ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'.
   source_resolutionCalls support env r /\ source_piDomainsResolved support(cv_type cv) /\ ~source_piDomsMentionAny names(cv_type cv) /\
   ALL(source_constsResolve support)(APPEND ds holes) /\ source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
    INR(CONS(ks,closed)outs,st') ==> ALL(source_constsResolve support)(source_readCtorFields hi nf closed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`
    (X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_piDomainsResolved support crest` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NONREC_CREST_DOMAINS_RESOLVES THEN
    MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`] THEN
    ASM_REWRITE_TAC[SOURCE_DOMAINS_LEVELS_RESOLVED;SOURCE_PI_DOMS_LEVELS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)nds` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELDS_DOMAINS_RESOLVES THEN MAP_EVERY EXISTS_TAC[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
     `(fuel:kexpr->num)crest`;`prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;
     `ks:source_nest_kind list`;`body:kexpr`;`next:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_READ_CTOR_DOMAINS_RESOLVES THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_DOMAINS_RESOLVES THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_RES_HEAD_DOMAINS_RESOLVED]);;
let source_resolution_read_domains_theorems=[
 "SOURCE_DOMAINS_ABSTRACT_RESOLVES",SOURCE_DOMAINS_ABSTRACT_RESOLVES;
 "SOURCE_DOMAINS_CLOSE_RESOLVES",SOURCE_DOMAINS_CLOSE_RESOLVES;
 "SOURCE_CLOSE_TELESCOPE_DOMAINS_RESOLVES",SOURCE_CLOSE_TELESCOPE_DOMAINS_RESOLVES;
 "SOURCE_RES_HEAD_DOMAINS_RESOLVED",SOURCE_RES_HEAD_DOMAINS_RESOLVED;
 "SOURCE_STRIP_PIS_DOMAINS_RESOLVES",SOURCE_STRIP_PIS_DOMAINS_RESOLVES;
 "SOURCE_READ_CTOR_DOMAINS_RESOLVES",SOURCE_READ_CTOR_DOMAINS_RESOLVES;
 "SOURCE_NONREC_CTOR_FIELDS_RESOLVES",SOURCE_NONREC_CTOR_FIELDS_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION READ DOMAINS VERIFIED] %s\n%!" name)source_resolution_read_domains_theorems;;
