(* The selected normalized entry was produced by checking exactly the
   constructor record consumed by classCtorOf, including its field count. *)
open Con_leche;;
open Source_pass_ctor_origin;;
open Source_nf_class_trace;;
open Source_nf_field_arity;;
let SOURCE_BLOCK_PASS_SELECTED_CTOR_TRACE = prove
 (`!r fe p isRec q tys ms c ca entry.
   source_nameNodup(MAP(\ca. cv_name(FST ca))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_classesNfs r(source_flattenEnv(source_passEnv q))(source_passShape q)tys
     (source_passTable q)(source_passClasses q)=INR ms /\
   MEM ca(source_majorCtors(source_getDefault ms c source_defaultMajor)) /\
   MEM entry(FILTER(\e. source_nfCtor e=cv_name(FST ca))
     (source_majorNfs(source_getDefault ms c source_defaultMajor))) ==>
   ?ctx rootHoles fuel prog hi us ds names holes crest ty u st ks nds body st'.
    source_blockNestCtx(source_passShape q)(source_passFormers q)
     (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,rootHoles) /\
    source_ctxFind ctx=Env_find(source_flattenEnv(source_passEnv q)) /\
    source_ctxNames ctx=source_memberNames(source_passShape q) /\
    source_hiAt ctx(LENGTH prog)=hi /\
    source_nfCaller ctx(source_passCtors q)rootHoles prog hi us ds names holes(FST ca)(SND ca) /\
    entry=source_nestCtorNf ctx prog hi us ds(FST ca)nds body /\
    source_nameNodup(cv_lparams(FST ca)) /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams(FST ca))us(cv_type(FST ca)))=SOME crest /\
    source_call_infer r(source_flattenEnv(source_passEnv q))hi crest=INR ty /\
    source_ensureSort r(source_flattenEnv(source_passEnv q))hi ty=INR u /\
    source_nestFields(source_nestPos r(source_flattenEnv(source_passEnv q))ctx fuel)
      prog hi(SND ca)0 crest st=INR(ks,(nds,(body,st')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `tys:kexpr list`;`ms:source_target_major list`;`c:num`;`cv_name(FST(ca:constant_val#num))`;`entry:source_nest_ctor_nf`]
    SOURCE_BLOCK_PASS_SELECTED_NF_TRACE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `rootHoles:kexpr list`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN REWRITE_TAC[SOURCE_NF_TRACED] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cv_name cv=cv_name(FST(ca:constant_val#num))` ASSUME_TAC THENL
   [UNDISCH_TAC `MEM entry(FILTER(\e. source_nfCtor e=cv_name(FST(ca:constant_val#num)))
     (source_majorNfs(source_getDefault ms c source_defaultMajor)))` THEN
    ASM_REWRITE_TAC[MEM_FILTER;SOURCE_NEST_CTOR_NF;SOURCE_NFCTOR] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `(cv:constant_val,nf:num)=ca` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_NF_CALLER_SELECTED_IDENTITY THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `tys:kexpr list`;`ms:source_target_major list`;`ctx:source_nest_ctx`;`rootHoles:kexpr list`;
      `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`c:num`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `FST(ca:constant_val#num)=cv /\ SND ca=nf` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FST;SND];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`rootHoles:kexpr list`;`fuel:num`;`prog:source_nest_hole list`;
    `hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;
    `st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXFIND];
    ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXNAMES];
    ASM_MESON_TAC[SOURCE_NF_CALLER_DEPTH]]);;
let source_selected_ctor_trace_theorems=["SOURCE_BLOCK_PASS_SELECTED_CTOR_TRACE",SOURCE_BLOCK_PASS_SELECTED_CTOR_TRACE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SELECTED CTOR TRACE VERIFIED] %s\n%!" name)source_selected_ctor_trace_theorems;;
