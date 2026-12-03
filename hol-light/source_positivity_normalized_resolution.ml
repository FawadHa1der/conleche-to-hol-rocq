(* Actual positivity derivations preserve the historical names in their
   normalized fields and return body. Restoring the checked hole images
   therefore preserves the complete annotated constructor type. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_resolution_inputs;;
open Source_resolution_syntax;;
open Source_resolution_crest;;
open Source_resolution_positivity;;
open Source_nest_images_resolution;;
open Source_declaration_checks;;
open Source_nest_fields;;
open Source_nest_records;;
let SOURCE_POS_NORMALIZED_RESOLVED = new_recursive_definition source_pos_judgement_RECURSION
 `(!env prog dep kb e kind nf.
   source_posNormalizedResolved env(SourcePosField prog dep kb e kind nf) <=> source_constsResolve env nf) /\
  (!env prog base n j cur ks nds body.
   source_posNormalizedResolved env(SourcePosTele prog base n j cur ks nds body) <=>
    ALL(source_constsResolve env)nds /\ source_constsResolve env body) /\
  (!env prog hi us ds names holes cs.
   source_posNormalizedResolved env(SourcePosCtors prog hi us ds names holes cs) <=> T) /\
  (!env prog us ds grp. source_posNormalizedResolved env(SourcePosFrame prog us ds grp) <=> T)`;;
let SOURCE_POS_DERIV_NORMALIZED_RESOLVED = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==>
   source_resolutionCalls env env r /\ source_posInputResolved env j ==> source_posNormalizedResolved env j`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_INPUT_RESOLVED;SOURCE_POS_NORMALIZED_RESOLVED;ALL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];
    SUBGOAL_THEN `source_constsResolve env(EForall a b)` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `source_constsResolve env(source_inst1(EFVar dep a)0 b)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_RESOLVE_ABSTRACT THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];
    ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];
    ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];
    SUBGOAL_THEN `source_constsResolve env a /\ source_constsResolve env b` STRIP_ASSUME_TAC THENL
     [ACCEPT_TAC(REWRITE_RULE[SOURCE_CONSTS_RESOLVE](ASSUME `source_constsResolve env(EForall a b)`));ALL_TAC] THEN
    SUBGOAL_THEN `source_constsResolve env(source_inst1(EFVar(base+j)a)0 b)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
    ASM_MESON_TAC[]]);;
let SOURCE_POS_TELE_NORMALIZED_RESOLVED = prove
 (`!r env ctx prog base n j cur ks nds body ts.
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\
   source_resolutionCalls env env r /\ source_constsResolve env cur ==>
   ALL(source_constsResolve env)nds /\ source_constsResolve env body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `SourcePosTele prog base n j cur ks nds body`;`ts:source_pos_tree list`]SOURCE_POS_DERIV_NORMALIZED_RESOLVED) THEN
  REWRITE_TAC[SOURCE_POS_INPUT_RESOLVED;SOURCE_POS_NORMALIZED_RESOLVED] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_POS_RESTORED_NF_RESOLVED = prove
 (`!r env ctx prog hi nf crest ks nds body ts us ds cv.
   source_posDeriv r env ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts /\
   source_resolutionCalls env env r /\ source_constsResolve env crest /\
   ALL(source_resolved env)(source_ctxNames ctx) /\ ALL(source_constsResolve env)(source_ctxParams ctx) /\
   ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))prog ==>
   source_constsResolve env(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `hi:num`;`nf:num`;`0`;`crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;
   `body:kexpr`;`ts:source_pos_tree list`]SOURCE_POS_TELE_NORMALIZED_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  REWRITE_TAC[SOURCE_NEST_CTOR_NF;SOURCE_NFTYPE] THEN MATCH_MP_TAC SOURCE_REPLACE_FVARS_RESOLVES THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_HOLE_IMAGES_RESOLVED THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_RESOLVES THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_positivity_normalized_resolution_theorems=[
 "SOURCE_POS_DERIV_NORMALIZED_RESOLVED",SOURCE_POS_DERIV_NORMALIZED_RESOLVED;
 "SOURCE_POS_TELE_NORMALIZED_RESOLVED",SOURCE_POS_TELE_NORMALIZED_RESOLVED;
 "SOURCE_POS_RESTORED_NF_RESOLVED",SOURCE_POS_RESTORED_NF_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NORMALIZED RESOLUTION VERIFIED] %s\n%!" name)source_positivity_normalized_resolution_theorems;;
