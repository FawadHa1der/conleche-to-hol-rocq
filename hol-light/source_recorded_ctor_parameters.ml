(* Every stored constructor row retains the actual checked parameter
   agreement after constructor installation. *)
open Con_leche;;
open Source_checked_ctor_parameters;;
open Source_ctor_retained_names;;
open Source_recorded_ctor_value_selection;;
let SOURCE_CHECKED_RECORDED_CTOR_PARAMETERS = prove
 (`!S cval env next out r p isRec cvs p1 ctx hs css sorts iws outs.
   SetTheory S /\ GradedTransfer S cval env next out /\
   (!phi. source_callsSound S cval env phi r) /\ (!phi. source_callsSound S next out phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockLevelParams p /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors r out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) ==>
   source_lfpCtorParameters S(source_recordedLfpData S cval env ctx iws p1 outs)
    (source_recordedCtorReadings S cval env next out ctx iws p1 outs)
    (source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_allCtors p1=source_allCtors p /\ source_ctxNames ctx=source_memberNames p1 /\
    source_ctxNumParams ctx=source_bs_nP p1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_CTORS];
      ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];
      ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT;SOURCE_BLOCK_INDS_PARAMETER_COUNT]];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_lfpParams(source_recordedLfpData S cval env ctx iws p1 outs))=source_bs_nP p1`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_RECORDED_LFP_PARAMETER_COUNT];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_CTOR_PARAMETERS;SOURCE_RECORDED_LFP_RAW;SOURCE_RECORDED_LFP_HEADER] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`;`fs:kexpr list`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `m:num`;`j:num`;`fs:kexpr list`]SOURCE_RECORDED_VALUE_ROW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `ks:source_nest_kind list`
    (X_CHOOSE_THEN `closed:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `MEM(cv,m,j,nf,closed)(source_recordedCtorEntries p1 outs)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECORDED_VALUE_ENTRY THEN EXISTS_TAC `ks:source_nest_kind list` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`nf:num`] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_CTORNAMES;SOURCE_NTH_OPTION_MAP] THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_MAP;FST];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CTORS_LOOKUP_MEMBER THEN
    ASM_MESON_TAC[SOURCE_CTOR_ENTRY_STORED];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LFP_CTOR_PARAM_LAW_RETAINED THEN
  MAP_EVERY EXISTS_TAC[`next:kname->(kname->num)->V`;`out:kenv`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_CTOR_PARAM_LAW THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;`hs:kexpr list`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`m:num`;`j:num`;`nf:num`] THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[GSYM(ASSUME `source_allCtors p1=source_allCtors p`)] THEN
    MATCH_MP_TAC SOURCE_CONSTRUCTED_CTORS_RETAINED_NAMES THEN
    MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LIST_FRESH THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`cvs:constant_val list`;
      `r:source_calls`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`] THEN ASM_REWRITE_TAC[]]);;
let source_recorded_ctor_parameters_theorems=["SOURCE_CHECKED_RECORDED_CTOR_PARAMETERS",SOURCE_CHECKED_RECORDED_CTOR_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECORDED CTOR PARAMETERS VERIFIED] %s\n%!" name)source_recorded_ctor_parameters_theorems;;
