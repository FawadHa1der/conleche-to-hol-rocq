(* Actual execution of a retained historical recursor supplies arity in
   the later environment. Its typed nonpoint call then supplies the exact
   original-model input fit without restricting new argument syntax. *)
open Con_leche;;
open Source_declaration_checks;;
open Source_nat_reduction;;
open Source_rec_names_accepted;;
open Source_rec_value_lookup;;
open Source_syntax;;
open Source_retained_rec_graded_input;;
open Source_resolution_reading;;
open Source_rec_dispatch;;
let SOURCE_RETAINED_REC_IOTA_INPUT = prove
 (`!S cval env blocks g rd r p nested params tbl ms cvs block rows envR incoming gens recOf j q phi rho us find
     mode calls d e result runtimeVal runtimeEnv.
   let next=runtimeVal in
   let out=runtimeEnv in
   SetTheory S /\
   source_retainedNames(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)runtimeVal runtimeEnv /\
   source_generationReady g /\ source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens(source_readClasses rd)=INR rows /\ source_nthOption rows j=SOME q /\
   getAppFn e=EConst(cv_name(FST q))us /\ source_runIota mode calls out d e=INR(SOME result) /\
   GradedDenoted S next out(source_readAt d e)phi rho /\ ~(interp S next out(source_readAt d e)phi rho=st_pt S) ==>
   ?c fvs major. source_nthOption(source_readClasses rd)j=SOME c /\ source_getDefault(source_readClasses rd)j 0=c /\
    MEM c(source_readClasses rd) /\ cv_lparams(FST q)=source_recCommonLps p /\
    source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
    source_classGenRecTy g c=SOME(cv_type(FST q)) /\
    source_rulePrefixAt p j=LENGTH(source_genPrefix g) /\
    source_majorIdxAt p j=LENGTH(source_genPrefix g)+LENGTH fvs /\
    source_spineFit S cval env(Level_substFn phi(source_recCommonLps p)us)(\i. st_empty S)
      (source_recursorFields g fvs major)(MAP(\a. interp S next out(source_readAt d a)phi rho)(getAppArgs e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nameNodup(MAP(\q:constant_val#source_target_major#kexpr list. cv_name(FST q))rows)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GEN_REC_NAMES_NODUP THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`nested:bool`;`params:kexpr list`;
      `tbl:source_nest_ctor_nf list`;`rd:source_class_read`;`ms:source_target_major list`;`cvs:constant_val list`;
      `block:constant_info list`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `Env_find(source_consBlockRecsT find p 0 rows env)(cv_name(FST(q:constant_val#source_target_major#kexpr list)))=
    SOME(CIRec(FST q)(source_majorIdxAt p j)(source_rulePrefixAt p j)
      (source_tgtStoredRules find(FST q)(source_rulePrefixAt p j)(FST(SND q))(SND(SND q))))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;
      `p:source_block_shape`;`0`;`env:kenv`;`j:num`;`q:constant_val#source_target_major#kexpr list`]SOURCE_RECS_LOOKUP_INDEX) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find runtimeEnv(cv_name(FST(q:constant_val#source_target_major#kexpr list)))=
    SOME(CIRec(FST q)(source_majorIdxAt p j)(source_rulePrefixAt p j)
      (source_tgtStoredRules find(FST q)(source_rulePrefixAt p j)(FST(SND q))(SND(SND q))))` ASSUME_TAC THENL
   [MP_TAC(SPEC `cv_name(FST(q:constant_val#source_target_major#kexpr list))`
      (REWRITE_RULE[SOURCE_RETAINED_NAMES](ASSUME
        `source_retainedNames(source_graphRecReadings S cval env blocks g rd rows)
          (source_consBlockRecsT find p 0 rows env)runtimeVal runtimeEnv`))) THEN
    ANTS_TAC THENL [REWRITE_TAC[SOURCE_RESOLVED] THEN ASM_REWRITE_TAC[distinctness "option"];STRIP_TAC] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(getAppArgs e)=source_majorIdxAt p j+1` ASSUME_TAC THENL
   [MP_TAC(SPECL[`mode:source_mode`;`calls:source_calls`;`runtimeEnv:kenv`;`d:num`;
      `e:kexpr`;`result:kexpr`;`cv_name(FST(q:constant_val#source_target_major#kexpr list))`;`us:klevel list`;
      `FST(q:constant_val#source_target_major#kexpr list)`;`source_majorIdxAt p j`;`source_rulePrefixAt p j`;
      `source_tgtStoredRules find(FST(q:constant_val#source_target_major#kexpr list))(source_rulePrefixAt p j)(FST(SND q))(SND(SND q))`]
      Source_rec_dispatch.SOURCE_STORED_RECURSOR_ARITY) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d e=mkAppN(EConst(cv_name(FST(q:constant_val#source_target_major#kexpr list)))us)
    (MAP(source_readAt d)(getAppArgs e))` ASSUME_TAC THENL
   [MP_TAC(AP_TERM `source_readAt d`(SPEC `e:kexpr`MKAPPN_GETAPP)) THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`MAP(source_readAt d)(getAppArgs e)`,`args:kexpr list`])
    (fst(strip_forall(concl SOURCE_RETAINED_REC_GRADED_INPUT))))SOURCE_RETAINED_REC_GRADED_INPUT) THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF;GSYM MAP_o;o_DEF] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[LENGTH_MAP;GSYM(ASSUME `source_readAt d e=mkAppN(EConst(cv_name(FST(q:constant_val#source_target_major#kexpr list)))us)
       (MAP(source_readAt d)(getAppArgs e))`)] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_retained_rec_iota_input_theorems=["SOURCE_RETAINED_REC_IOTA_INPUT",SOURCE_RETAINED_REC_IOTA_INPUT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED REC IOTA INPUT VERIFIED] %s\n%!" name)source_retained_rec_iota_input_theorems;;
