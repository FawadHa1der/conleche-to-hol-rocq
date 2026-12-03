(* The named-field induction case selects its actual stored presentation
   and lowers the executed key check exactly when cache reuse resets the
   frame to the root. No chosen datum or key-satisfaction premise remains. *)
open Con_leche;;
open Source_nest_records;;

open Source_positivity_named_frame;;
open Source_positivity_expansion_frame_selection;;
open Source_positivity_stage_scope;;
open Source_stored_prior_records;;
open Source_positivity_monotone_drop;;
open Source_container_depth_lower;;
open Source_positivity_monotone_context;;
open Source_positivity_frame_monotone;;
let SOURCE_POS_EXPANSION_NAMED_MONO = prove
 (`!S env cval blocks phi r ctx prog anc us ds indices n np local ni cty grp ts k rel.
   SetTheory S /\ EnvModel_pred S env cval /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_posExpansionScope env blocks(source_ctxNames ctx) /\
   ~MEM n(source_ctxNames ctx) /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\
   source_posDeriv r env ctx(SourcePosFrame anc us ds grp)ts /\ MEM n(MAP FST grp) /\
   source_nestContainer ctx n=SOME(np,local) /\ 0<np /\ LENGTH ds=np /\ LENGTH indices=ni /\
   ALL(source_frame(source_hiAt ctx(LENGTH anc)))ds /\ (anc=prog \/ anc=[]) /\
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,cty) /\
   source_frame(source_hiAt ctx(LENGTH anc)+k)(mkAppN(EConst n us)(APPEND ds indices)) /\
   source_nestedVariableTypes S cval env phi rel(source_hiAt ctx(LENGTH anc)+k)(mkAppN(EConst n us)(APPEND ds indices)) /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)indices /\
   source_posMonoContext S ctx prog(source_hiAt ctx(LENGTH anc)+k)rel /\
   source_posFrameMono S cval env phi ctx anc us ds grp ==>
   source_monoOn S cval env phi rel(source_readAt(source_hiAt ctx(LENGTH anc)+k)(mkAppN(EConst n us)(APPEND ds indices)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC(CONJUNCTS th)) THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
   `r:source_calls`;`ctx:source_nest_ctx`;`anc:source_nest_hole list`;`us:klevel list`;`ds:kexpr list`;
   `grp:(kname#kexpr)list`;`ts:source_pos_tree list`;`n:kname`;`np:num`;`local:(constant_val#num)list`]
    SOURCE_POS_EXPANSION_FRAME_STORED_MEMBER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_hiAt ctx 0<=source_hiAt ctx(LENGTH(prog:source_nest_hole list))` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[LE_ADD;ADD_ASSOC];ALL_TAC] THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(anc:source_nest_hole list))<=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`
   ASSUME_TAC THENL [MESON_TAC[ASSUME `anc:source_nest_hole list=prog \/ anc=[]`;
     ASSUME `source_hiAt ctx 0<=source_hiAt ctx(LENGTH(prog:source_nest_hole list))`;LENGTH;LE_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestInstType ctx(source_hiAt ctx(LENGTH(anc:source_nest_hole list)))(SourceNestKey n us ds)=INR(ni,cty)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_INST_TYPE_LOWER THEN EXISTS_TAC `source_hiAt ctx(LENGTH(prog:source_nest_hole list))` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_posMonoContext S ctx anc(source_hiAt ctx(LENGTH(anc:source_nest_hole list)))(source_dropRel k rel)` ASSUME_TAC THENL
   [DISJ_CASES_THEN2
     (fun eq -> SUBST_ALL_TAC eq THEN MATCH_MP_TAC SOURCE_POS_MONO_CONTEXT_DROP THEN
      REWRITE_TAC[LE_REFL] THEN FIRST_ASSUM ACCEPT_TAC)
     (fun eq -> SUBST_ALL_TAC eq THEN RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN REWRITE_TAC[LENGTH] THEN
      MATCH_MP_TAC SOURCE_POS_MONO_CONTEXT_ROOT THEN EXISTS_TAC `prog:source_nest_hole list` THEN FIRST_ASSUM ACCEPT_TAC)
     (ASSUME `anc:source_nest_hole list=prog \/ anc=[]`);ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`anc:source_nest_hole list`;`m:num`;`n:kname`;`cv:constant_val`;
   `caps:ind_caps`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`source_hiAt ctx(LENGTH(anc:source_nest_hole list))`;
   `k:num`;`ni:num`;`cty:kexpr`;`grp:(kname#kexpr)list`;`rel:(num->V)->(num->V)->bool`]SOURCE_POS_NAMED_FRAME_MONO) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[]);;
let source_positivity_expansion_named_mono_theorems=["SOURCE_POS_EXPANSION_NAMED_MONO",SOURCE_POS_EXPANSION_NAMED_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EXPANSION NAMED MONO VERIFIED] %s\n%!" name)source_positivity_expansion_named_mono_theorems;;
