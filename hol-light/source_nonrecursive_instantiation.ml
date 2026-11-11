(* Exact parameter specialization preserves the nonrecursive-domain test and
   missing-hole property before canonical member applications are replaced. *)
open Con_leche;;
open Source_domain_gaps;;
open Source_nonrecursive_syntax;;
let SOURCE_MENTION_INSTANTIATE = prove
 (`!e names v k. ~source_mentionsAny names e /\ ~source_mentionsAny names v ==>
   ~source_mentionsAny names(source_inst1 v k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_MENTIONS_ANY;SOURCE_INST1;DE_MORGAN_THM] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_MENTIONS_ANY]) THEN ASM_MESON_TAC[]);;
let SOURCE_MENTION_PI_DOMAINS = prove
 (`!e names. ~source_mentionsAny names e ==> ~source_piDomsMentionAny names e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_MENTIONS_ANY;SOURCE_PI_DOMS_MENTION;DE_MORGAN_THM] THEN MESON_TAC[]);;
let SOURCE_PI_DOMS_INSTANTIATE = prove
 (`!e names v k. ~source_piDomsMentionAny names e /\ ~source_mentionsAny names v ==>
   ~source_piDomsMentionAny names(source_inst1 v k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMS_MENTION;SOURCE_INST1;DE_MORGAN_THM] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PI_DOMS_MENTION]) THEN
  ASM_MESON_TAC[SOURCE_MENTION_INSTANTIATE;SOURCE_MENTION_PI_DOMAINS]);;
let SOURCE_PI_DOMS_SPECIALIZE = prove
 (`!args names e out. ALL(\a. ~source_mentionsAny names a)args /\ ~source_piDomsMentionAny names e /\
   source_instPisWith args e=SOME out ==> ~source_piDomsMentionAny names out`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL;SOURCE_PI_DOMS_MENTION;DE_MORGAN_THM] THEN
  ASM_MESON_TAC[SOURCE_PI_DOMS_INSTANTIATE]);;
let SOURCE_PI_GAPS_SPECIALIZE = prove
 (`!args p e out. ALL(source_depthGap p)args /\ source_piDomainsGap p e /\
   source_instPisWith args e=SOME out ==> source_piDomainsGap p out`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL;SOURCE_PI_DOMAINS_GAP] THEN
  ASM_MESON_TAC[SOURCE_PI_DOMAINS_GAP_INSTANTIATE]);;
let SOURCE_PHS_NO_MENTIONS = prove
 (`!n names. ALL(\a. ~source_mentionsAny names a)(source_nestPhs n)`,
  REWRITE_TAC[SOURCE_NEST_PHS;GSYM ALL_MEM;MEM_MAP] THEN MESON_TAC[SOURCE_MENTIONS_ANY]);;
let SOURCE_PHS_GAPS = prove
 (`!n p. n<=p ==> ALL(source_depthGap p)(source_nestPhs n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM ALL_EL;SOURCE_NEST_PHS;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP;EL_LIST_OF_SEQ;LENGTH_LIST_OF_SEQ;I_THM;SOURCE_DEPTH_GAP] THEN
  ASM_MESON_TAC[LTE_TRANS;LT_REFL]);;
let source_nonrecursive_instantiation_theorems=[
 "SOURCE_MENTION_INSTANTIATE",SOURCE_MENTION_INSTANTIATE;
 "SOURCE_MENTION_PI_DOMAINS",SOURCE_MENTION_PI_DOMAINS;
 "SOURCE_PI_DOMS_INSTANTIATE",SOURCE_PI_DOMS_INSTANTIATE;
 "SOURCE_PI_DOMS_SPECIALIZE",SOURCE_PI_DOMS_SPECIALIZE;
 "SOURCE_PI_GAPS_SPECIALIZE",SOURCE_PI_GAPS_SPECIALIZE;
 "SOURCE_PHS_NO_MENTIONS",SOURCE_PHS_NO_MENTIONS;
 "SOURCE_PHS_GAPS",SOURCE_PHS_GAPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE INSTANTIATION VERIFIED] %s\n%!" name)source_nonrecursive_instantiation_theorems;;
