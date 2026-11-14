(* Actual accepted rule loops carry the original generated ordinary RHS
   membership contract, with its explicit original constructor-field fit. *)
open Con_leche;;
open Source_checked_ordinary_values;;
open Source_accepted_generator_identity;;
let SOURCE_ORDINARY_RULE_MEMBERSHIP = new_definition
 `source_ordinaryRuleMembership g c x rhs <=> ?fvs res ws.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    (!S cval env phi rho prefix fields. SetTheory S /\ LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\
     source_spineFit S cval env phi rho(source_readFields 0(APPEND(source_genPrefix g)(MAP source_fvarTypeD fvs)))
      (APPEND prefix fields) ==>
     st_mem S(spine_apps S(interp S cval env(source_readAt 0 rhs)phi rho)(APPEND prefix fields))
      (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fvs)(source_ordinaryConclusion g c x fvs res))
       phi(source_consValues fields(source_consValues prefix rho))))`;;
let SOURCE_CHECKED_ORDINARY_RULE_CONTRACT = prove
 (`!r envT envR g recOf cv c rhss j x rhs.
   source_generationReady g /\ ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
   source_classRulesOk r envT envR g recOf cv c(source_getDefault(source_genCtors g)c [])=INR rhss /\
   source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\ source_nthOption rhss j=SOME rhs /\
   ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==> source_ordinaryRuleMembership g c x rhs`,
  REWRITE_TAC[SOURCE_ORDINARY_RULE_MEMBERSHIP] THEN MESON_TAC[SOURCE_CHECKED_ORDINARY_RULE_MEMBER]);;
let SOURCE_CHECKED_ORDINARY_ROWS = prove
 (`!r envT envR g recOf cvs cs out.
   source_generationReady g /\ ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   !cv m rhss. MEM(cv,m,rhss)out ==>
    ?c. MEM c cs /\ m=source_getDefault(source_genClasses g)c source_defaultMajor /\
     (!j x rhs. source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\ source_nthOption rhss j=SOME rhs /\
      ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==> source_ordinaryRuleMembership g c x rhs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`cs:num list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;`g:source_class_gen`;
    `recOf:num->kname option`;`out:(constant_val#source_target_major#kexpr list)list`;`cv:constant_val`;
    `m:source_target_major`;`rhss:kexpr list`]SOURCE_CHECKED_REC_RULE_ROW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CHECKED_ORDINARY_RULE_CONTRACT THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`envT:kenv`;`envR:kenv`;`recOf:num->kname option`;`cv:constant_val`;`rhss:kexpr list`;`j:num`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_PASS_ORDINARY_RULE_MEMBERSHIP = prove
 (`!r fe rawp isRec q env2 nested block out.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors rawp)) /\
   source_envScoped(source_flattenEnv fe) /\ source_whnfFrames r(source_flattenEnv(source_passEnv q)) /\
   source_checkBlockPass r fe rawp isRec=INR q /\
   env2=source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_genRecCheck r env2(source_passShape q)nested(source_passParams q)(source_passTable q)
     (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out ==>
   ?g stream gens. source_generationReady g /\
    ALL(source_keyFunctional(\x. cv_name(source_ctorVal x)))(source_genCtors g) /\
    source_genNumParams g=source_bs_nP(source_passShape q) /\ source_genParams g=source_passParams q /\
    source_genSlots g=source_readSlots(source_passReading q) /\
    source_classRecTysOk r env2 g(source_blockK(source_passShape q))(source_bs_recs(source_passShape q))
      stream(source_readClasses(source_passReading q))=INR gens /\
    (!cv m rhss. MEM(cv,m,rhss)out ==>
     ?c. MEM c(source_readClasses(source_passReading q)) /\ m=source_getDefault(source_genClasses g)c source_defaultMajor /\
      (!j x rhs. source_nthOption(source_getDefault(source_genCtors g)c [])j=SOME x /\ source_nthOption rhss j=SOME rhs /\
       ALL(\k. k=SourceFieldOrdinary)(source_ctorKinds x) ==> source_ordinaryRuleMembership g c x rhs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`rawp:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `env2:kenv`;`nested:bool`;`block:constant_info list`;`out:(constant_val#source_target_major#kexpr list)list`]
    SOURCE_PASS_GENERATOR_READY_KEYS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`stream:constant_val list`;`gens:constant_val list`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CHECKED_ORDINARY_ROWS THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env2:kenv`;
    `source_classFeR(source_passShape q)(source_genClasses g)gens(source_readClasses(source_passReading q))env2`;
    `source_classRecOf(source_readClasses(source_passReading q))gens`;`gens:constant_val list`] THEN ASM_REWRITE_TAC[]);;
let source_pass_ordinary_values_theorems=[
 "SOURCE_CHECKED_ORDINARY_RULE_CONTRACT",SOURCE_CHECKED_ORDINARY_RULE_CONTRACT;
 "SOURCE_CHECKED_ORDINARY_ROWS",SOURCE_CHECKED_ORDINARY_ROWS;
 "SOURCE_PASS_ORDINARY_RULE_MEMBERSHIP",SOURCE_PASS_ORDINARY_RULE_MEMBERSHIP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Open theorem in "^name);
 Printf.printf "[SOURCE PASS ORDINARY VALUES VERIFIED] %s\n%!" name)source_pass_ordinary_values_theorems;;
