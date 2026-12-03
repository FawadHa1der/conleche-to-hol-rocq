(* The accepted constructor equation is expressed in the actual recorded
   constructor reading, then transported through retained recursor names.
   The constructor may be recursive or erased by the source Prop rules. *)
open Con_leche;;
open Source_inference;;
open Source_ctor_table_fields;;
open Source_projection_field_retained;;
open Source_projection_table_row_members;;
open Source_eta_names_block;;
open Source_pass_ctor_metadata;;
open Source_ctor_installer_fresh;;
open Source_block_formers;;
open Source_ctor_installed_values;;
open Source_ctor_model_fold;;
open Source_table_flatten;;
open Source_table_records;;
open Source_projection_syntax;;
open Source_declaration_checks;;
let SOURCE_PASS_TABLE_FIELD_ENTRY = prove
 (`!S priorval normalval iws r base p isRec q ctx hs outs st nextval env ms cv nf sorts.
   SetTheory S /\ source_checkBlockPass r base p isRec=INR q /\
   source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
   source_nestRoot r(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)
    source_emptyNestState=INR(outs,st) /\
   MEM(ms,[(cv,nf)],[sorts])(source_zip(source_bs_members(source_passShape q))
    (source_zip(source_passCtors q)(source_passSorts q))) /\
   source_retainedNames
    (source_recordedCtorReadings S priorval(source_flattenEnv base)normalval
      (source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))nextval env ==>
   !tn lps sort bodies guards i.
    source_fieldEntryLaw S nextval env i
      (source_tableEntry(SourceProjTable tn lps(source_bs_nP(source_passShape q))(cv_name cv)nf sort bodies guards)i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`base:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `normalEnv:kenv` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_allCtors(source_passShape q)=source_allCtors p /\
    source_flat(source_passCtors q)=source_allCtors p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_CTORS;SOURCE_BLOCK_PASS_CTOR_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(cv:constant_val,nf:num)(source_allCtors p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TABLE_ROW_CTOR_MEMBER];ALL_TAC] THEN
  SUBGOAL_THEN `source_resolved
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q)))(cv_name cv)` ASSUME_TAC THENL
   [SUBGOAL_THEN `Env_find
      (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
       (source_flattenEnv(source_passEnv q)))(cv_name cv)=
       SOME(CICtor cv(source_bs_nP(source_passShape q))nf)` ASSUME_TAC THENL
     [REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT] THEN MATCH_MP_TAC SOURCE_CTORS_LOOKUP_MEMBER THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[SOURCE_RESOLVED;distinctness "option"]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;
    `source_recordedCtorReadings S priorval(source_flattenEnv base)normalval
      (source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs`;
    `source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
      (source_flattenEnv(source_passEnv q))`;
    `nextval:kname->(kname->num)->V`;`env:kenv`;`i:num`;
    `source_tableEntry(SourceProjTable tn lps(source_bs_nP(source_passShape q))(cv_name cv)nf sort bodies guards)i`]
    SOURCE_FIELD_ENTRY_RETAINED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_TABLE_ENTRY;SOURCE_PE_CTOR;SOURCE_TABLE_CTOR];ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`priorval:kname->(kname->num)->V`;`normalval:kname->(kname->num)->V`;
    `iws:(kname->num)->num->num`;`r:source_calls`;`source_flattenEnv base`;
    `p:source_block_shape`;`isRec:bool`;`normalEnv:kenv`;`source_passFormers q`;`source_passShape q`;
    `ctx:source_nest_ctx`;`hs:kexpr list`;`source_passCtors q`;`source_passSorts q`;
    `outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`;`cv:constant_val`;`nf:num`]
    SOURCE_ACCEPTED_CTOR_TABLE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL[`tn:kname`;`lps:kname list`;`sort:klevel`;`bodies:kexpr list`;`guards:klevel list`;`i:num`]) THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT]);;
let source_projection_pass_field_entry_theorems=["SOURCE_PASS_TABLE_FIELD_ENTRY",SOURCE_PASS_TABLE_FIELD_ENTRY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION PASS FIELD ENTRY VERIFIED] %s\n%!" name)source_projection_pass_field_entry_theorems;;
