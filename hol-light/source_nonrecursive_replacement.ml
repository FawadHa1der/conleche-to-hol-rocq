(* Canonical member replacement changes constructor result heads but preserves
   every nonrecursive domain. Actual binding replacement then uses only the
   parameter images in these domains. *)
open Con_leche;;
open Source_domain_gaps;;
open Source_nonrecursive_syntax;;
let SOURCE_CANON_SUB_FVAR = prove
 (`!names us np c vs h. source_nestCanonSub names us np c vs=SOME h ==>
   ?i ty. h=EFVar i ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[]);;
let SOURCE_CANON_APPHOLE_FVAR = prove
 (`!names us np b n e h. source_appHole(source_nestCanonSub names us np)b n e=SOME h ==>
   ?i ty. h=EFVar i ty`,
  MESON_TAC[SOURCE_APP_HOLE_ORIGIN;SOURCE_CANON_SUB_FVAR]);;
let SOURCE_FVAR_CHOICE_DOMAINS = prove
 (`!opt:kexpr option. !e. (!h. opt=SOME h ==> ?i ty. h=EFVar i ty) /\ FST(source_piBinders e)=[] ==>
   FST(source_piBinders(match opt with SOME h -> h | NONE -> e))=[]`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `opt:kexpr option`(cases "option")) THEN
  REWRITE_TAC[distinctness "option";injectivity "option"] THEN
  MESON_TAC[SOURCE_PI_BINDERS;FST]);;
let SOURCE_CANON_DOMAINS_UNCHANGED = prove
 (`!e names us np b n. ~source_piDomsMentionAny names e ==>
   FST(source_piBinders(source_replaceApps(source_nestCanonSub names us np)b n e))=FST(source_piBinders e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMS_MENTION;DE_MORGAN_THM;SOURCE_REPLACE_APPS;SOURCE_PI_BINDERS;FST] THENL
   [MATCH_MP_TAC SOURCE_FVAR_CHOICE_DOMAINS THEN REWRITE_TAC[SOURCE_PI_BINDERS;FST] THEN MESON_TAC[SOURCE_CANON_APPHOLE_FVAR];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_FVAR_CHOICE_DOMAINS THEN REWRITE_TAC[SOURCE_PI_BINDERS;FST] THEN MESON_TAC[SOURCE_CANON_APPHOLE_FVAR];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_CANON_REPLACE_ABSENT] THEN ASM_MESON_TAC[]]);;
let SOURCE_REPLACE_PARAMETER_GAPS = prove
 (`!e d f p. source_fvarRange e<=d /\
   (!i. i<d ==> ?image. f i=SOME image /\ source_depthGap p image) ==>
   source_depthGap p(source_replaceFVars f e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE;LE_0;LE_SUC_LT;SOURCE_REPLACE_FVARS;SOURCE_DEPTH_GAP] THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?image. (f:num->kexpr option)a0=SOME image /\ source_depthGap p image`
      (X_CHOOSE_THEN `image:kexpr` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ASM_REWRITE_TAC[]];
    MESON_TAC[];MESON_TAC[];MESON_TAC[];MESON_TAC[]]);;
let SOURCE_PI_DOMAIN_RANGES = prove
 (`!e d. source_fvarRange e<=d ==> ALL(\a. source_fvarRange a<=d)(FST(source_piBinders e))`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE;SOURCE_PI_BINDERS;FST;ALL] THEN MESON_TAC[]);;
let SOURCE_REPLACE_DOMAINS_GAPS = prove
 (`!e d f p. ALL(\a. source_fvarRange a<=d)(FST(source_piBinders e)) /\
   (!i. i<d ==> ?image. f i=SOME image /\ source_depthGap p image) /\
   (!i image. f i=SOME image ==> ?j ty. image=EFVar j ty) ==>
   source_piDomainsGap p(source_replaceFVars f e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_BINDERS;FST;ALL;SOURCE_REPLACE_FVARS;SOURCE_PI_DOMAINS_GAP] THENL
   [REPEAT STRIP_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `image:kexpr` ASSUME_TAC)(ISPEC `(f:num->kexpr option)a0`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_PI_DOMAINS_GAP] THEN ASM_MESON_TAC[SOURCE_PI_DOMAINS_GAP];
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SOURCE_REPLACE_PARAMETER_GAPS THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]]]);;
let source_nonrecursive_replacement_theorems=[
 "SOURCE_CANON_SUB_FVAR",SOURCE_CANON_SUB_FVAR;
 "SOURCE_CANON_APPHOLE_FVAR",SOURCE_CANON_APPHOLE_FVAR;
 "SOURCE_FVAR_CHOICE_DOMAINS",SOURCE_FVAR_CHOICE_DOMAINS;
 "SOURCE_CANON_DOMAINS_UNCHANGED",SOURCE_CANON_DOMAINS_UNCHANGED;
 "SOURCE_REPLACE_PARAMETER_GAPS",SOURCE_REPLACE_PARAMETER_GAPS;
 "SOURCE_PI_DOMAIN_RANGES",SOURCE_PI_DOMAIN_RANGES;
 "SOURCE_REPLACE_DOMAINS_GAPS",SOURCE_REPLACE_DOMAINS_GAPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE REPLACEMENT VERIFIED] %s\n%!" name)source_nonrecursive_replacement_theorems;;
