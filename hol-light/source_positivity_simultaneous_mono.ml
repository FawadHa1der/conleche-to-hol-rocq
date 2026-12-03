(* The actual instantiated positivity derivation is monotone simultaneously
   in fields, telescopes, constructor rows and nested stored frames. Only
   prior constructor records are required at the former-checking stage. *)
open Con_leche;;
open Graded_kernel;;
open Source_positivity_derivation;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_monotone_field_cases;;
open Source_positivity_monotone_steps;;
open Source_positivity_monotone_context;;
open Source_positivity_monotone_constructors;;
open Source_positivity_frame_monotone;;
open Source_positivity_scoped_named_field;;
open Source_positivity_stage_scope;;
open Source_stored_prior_records;;
open Source_positivity_variable_steps;;
open Source_positivity_node_frames;;
open Source_nested_variable_types;;
open Source_field_frames;;
let SOURCE_POS_MONO_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!S cval env phi r ctx prog dep kb e kind nf ts.
   source_posMonoJ S cval env phi r ctx(SourcePosField prog dep kb e kind nf)(ts:source_pos_tree list) <=>
    !rel. source_frame dep e /\ source_posMonoContext S ctx prog dep rel /\
     source_nestedVariableTypes S cval env phi rel dep e ==>
     source_monoOn S cval env phi rel(source_readAt dep e)) /\
  (!S cval env phi r ctx prog base n j cur ks nds body ts.
   source_posMonoJ S cval env phi r ctx(SourcePosTele prog base n j cur ks nds body)ts <=>
    !rel. source_frame(base+j)cur /\ source_posMonoContext S ctx prog(base+j)rel /\
     source_nestedVariableTypes S cval env phi rel(base+j)cur ==>
     source_teleMono S cval env phi rel(source_readFields(base+j)nds)) /\
  (!S cval env phi r ctx prog hi us ds names holes cs ts.
   source_posMonoJ S cval env phi r ctx(SourcePosCtors prog hi us ds names holes cs)ts <=>
    !cv nf. MEM(cv,nf)cs ==> source_posCtorMono S cval env phi r ctx prog hi us ds names holes cv nf) /\
  (!S cval env phi r ctx prog us ds grp ts.
   source_posMonoJ S cval env phi r ctx(SourcePosFrame prog us ds grp)ts <=>
    source_posFrameMono S cval env phi ctx prog us ds grp)`;;
let SOURCE_POS_INST_DERIV_MONO = prove
 (`!r env ctx j ts. source_posInstDeriv r env ctx j ts ==>
   !S cval phi blocks.
    SetTheory S /\ GradedEnvModel S env cval /\ source_callsSound S cval env phi r /\
    source_envScoped env /\ source_ctxFind ctx=Env_find env /\
    source_lfpStoredRecords S env cval blocks /\ source_posFormerScope env blocks(source_ctxNames ctx) /\
    source_lfpShapeCoverage blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
    source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks ==>
    source_posMonoJ S cval env phi r ctx j ts`,
  MATCH_MP_TAC(derive_strong_induction(SOURCE_POS_INST_DERIV_RULES,SOURCE_POS_INST_DERIV_INDUCT)) THEN
  REWRITE_TAC[SOURCE_POS_MONO_J;MEM;CONJUNCT1 SOURCE_READ_FIELDS;CONJUNCT1 SOURCE_TELE_MONO] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_POS_MONOTONE_ORDINARY_CASE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`w:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NESTED_VARIABLE_TYPED];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_POS_VARIABLE_PRODUCT_CASE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`a:kexpr`;`b:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`blocks:source_lfp_datum list`]) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_POS_MONOTONE_HOLE_CASE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `w:kexpr`;`i:num`;`ty:kexpr`;`h:source_nest_hole`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NESTED_VARIABLE_TYPED];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_POS_SCOPED_NAMED_FIELD_CASE THEN
    MAP_EVERY EXISTS_TAC[`blocks:source_lfp_datum list`;`r:source_calls`;`ctx:source_nest_ctx`;
     `prog:source_nest_hole list`;`prog:source_nest_hole list`;`w:kexpr`;`n:kname`;`us:klevel list`;
     `np:num`;`cs:(constant_val#num)list`;`ni:num`;`cty:kexpr`;`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GEM_LEGACY];
      ASM_MESON_TAC[SOURCE_POS_INST_DERIV_FORGET];
      ASM_MESON_TAC[SOURCE_POS_HEAD_MEMBER];
      FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`blocks:source_lfp_datum list`]) THEN
      ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_POS_SCOPED_NAMED_FIELD_CASE THEN
    MAP_EVERY EXISTS_TAC[`blocks:source_lfp_datum list`;`r:source_calls`;`ctx:source_nest_ctx`;
     `prog:source_nest_hole list`;`[]:source_nest_hole list`;`w:kexpr`;`n:kname`;`us:klevel list`;
     `np:num`;`cs:(constant_val#num)list`;`ni:num`;`cty:kexpr`;`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN
    ASM_REWRITE_TAC[LENGTH] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[GEM_LEGACY];
      ASM_MESON_TAC[SOURCE_POS_INST_DERIV_FORGET];
      FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`blocks:source_lfp_datum list`]) THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SOURCE_POS_FRAME_MONO_RULE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`n:kname`;`cty:kexpr`;`cs:(constant_val#num)list`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`blocks:source_lfp_datum list`]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC[`cv0:constant_val`;`nf0:num`] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [SUBGOAL_THEN `cv0:constant_val=cv /\ nf0:num=nf` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[PAIR_EQ];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SOURCE_POS_CTOR_MONO_BUILD THEN
      MAP_EVERY EXISTS_TAC[`crest:kexpr`;`ty:kexpr`;`sv:klevel`;`ks:source_nest_kind list`;`nds:kexpr list`;
       `body:kexpr`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[SOURCE_POS_INST_DERIV_FORGET];
        FIRST_X_ASSUM(fun th -> if free_in `nds:kexpr list`(concl th) then
         MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`blocks:source_lfp_datum list`]th)
         else failwith "constructor telescope induction") THEN ASM_REWRITE_TAC[ADD_CLAUSES]];
      FIRST_X_ASSUM(fun th -> if free_in `cs:(constant_val#num)list`(concl th) then
       MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`blocks:source_lfp_datum list`]th)
       else failwith "constructor tail induction") THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL[`cv0:constant_val`;`nf0:num`]) THEN ASM_REWRITE_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_POS_VARIABLE_TELE_STEP THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `a:kexpr`;`b:kexpr`;`k:source_nest_kind`;`ts:source_pos_tree list`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_POS_INST_DERIV_FORGET];
      FIRST_X_ASSUM(fun th -> if free_in `nds:kexpr list`(concl th) then failwith "field induction" else
       MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`blocks:source_lfp_datum list`]th)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_NESTED_VARIABLE_DOMAIN];
      FIRST_X_ASSUM(fun th -> if free_in `nds:kexpr list`(concl th) then
       MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`blocks:source_lfp_datum list`]th)
       else failwith "telescope tail induction") THEN ASM_REWRITE_TAC[]]]);;
let source_positivity_simultaneous_mono_theorems=[
 "SOURCE_POS_INST_DERIV_MONO",SOURCE_POS_INST_DERIV_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SIMULTANEOUS MONO VERIFIED] %s\n%!" name)source_positivity_simultaneous_mono_theorems;;
