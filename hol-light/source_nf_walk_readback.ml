(* Successful field normalization supplies the syntax bounds needed by
   the exact restored-record spine theorem. *)
open Con_leche;;
open Source_nf_spine_readback;;
open Source_normal_crest_fields;;
let SOURCE_NF_FIELD_SPINE_READBACK = prove
 (`!S cval env phi ctx prog hi dt target us ds cv nds body xs r checkEnv fuel nf crest st ks st'.
   source_whnfFrames r checkEnv /\ source_frame hi crest /\
   source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   source_nestFields(source_nestPos r checkEnv ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) ==>
   (source_spineFit S cval env phi target
     (source_readCtorFields dt nf(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body)))xs <=>
    source_spineFit S cval env phi(source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)
     (source_readFields hi nds)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=nf` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;`fuel:num`;
    `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
    `nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `prog:source_nest_hole list`;`hi:num`;`dt:num`;`target:num->V`;`us:klevel list`;`ds:kexpr list`;
    `cv:constant_val`;`nds:kexpr list`;`body:kexpr`;`xs:V list`]SOURCE_NF_SPINE_READBACK) THEN ASM_REWRITE_TAC[]);;
let SOURCE_NF_CREST_SPINE_READBACK = prove
 (`!S cval env phi ctx prog hi dt target us ds cv nds body xs r fuel nf crest st ks st'.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\ source_frame hi crest /\
   source_framedTypeAt S cval env phi(source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)hi crest /\
   source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) ==>
   (source_spineFit S cval env phi target
     (source_readCtorFields dt nf(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body)))xs <=>
    source_spineFit S cval env phi(source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)
     (source_readCtorFields hi nf crest)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `prog:source_nest_hole list`;`hi:num`;`dt:num`;`target:num->V`;`us:klevel list`;`ds:kexpr list`;
    `cv:constant_val`;`nds:kexpr list`;`body:kexpr`;`xs:V list`;`r:source_calls`;`env:kenv`;`fuel:num`;
    `nf:num`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`st':source_nest_state`]
    SOURCE_NF_FIELD_SPINE_READBACK) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_NORMAL_CREST_SPINE THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;
    `st:source_nest_state`;`ks:source_nest_kind list`;`body:kexpr`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[]);;
let source_nf_walk_readback_theorems=[
 "SOURCE_NF_FIELD_SPINE_READBACK",SOURCE_NF_FIELD_SPINE_READBACK;
 "SOURCE_NF_CREST_SPINE_READBACK",SOURCE_NF_CREST_SPINE_READBACK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF WALK READBACK VERIFIED] %s\n%!" name)source_nf_walk_readback_theorems;;
