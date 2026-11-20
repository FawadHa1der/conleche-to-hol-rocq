(* A recorded constructor was checked either by the actual root list or
   by a grown mutual group and its executed constructor lookup. *)
open Con_leche;;
open Source_root_property;;
let SOURCE_NF_CALLER = new_definition
 `source_nfCaller ctx css rootHoles prog hi us ds names holes cv nf <=>
   (prog=[] /\ hi=source_hiAt ctx 0 /\ us=MAP LParam(source_ctxLps ctx) /\
    ds=source_ctxParams ctx /\ names=source_ctxNames ctx /\ holes=rootHoles /\
    MEM(cv,nf)(source_flat css)) \/
   (?outer n cty np grp cs.
    source_nestGrowGroup ctx(source_hiAt ctx(LENGTH outer))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
    source_nestGroupCtors ctx np(MAP FST grp)=INR cs /\ MEM(cv,nf)cs /\
    prog=APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)(source_hiAt ctx(LENGTH outer)))grp))outer /\
    hi=source_hiAt ctx(LENGTH outer)+LENGTH grp /\ names=MAP FST grp /\
    holes=source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH outer)+i)(SND p))grp)`;;
let SOURCE_NF_CALLER_ROOT = prove
 (`!ctx css rootHoles cv nf. MEM(cv,nf)(source_flat css) ==>
   source_nfCaller ctx css rootHoles [] (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
    (source_ctxParams ctx)(source_ctxNames ctx)rootHoles cv nf`,
  REWRITE_TAC[SOURCE_NF_CALLER] THEN MESON_TAC[]);;
let SOURCE_NF_CALLER_GROUP = prove
 (`!ctx css rootHoles outer n cty np grp cs us ds cv nf.
   source_nestGrowGroup ctx(source_hiAt ctx(LENGTH outer))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
   source_nestGroupCtors ctx np(MAP FST grp)=INR cs /\ MEM(cv,nf)cs ==>
   source_nfCaller ctx css rootHoles
    (APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)(source_hiAt ctx(LENGTH outer)))grp))outer)
    (source_hiAt ctx(LENGTH outer)+LENGTH grp)us ds(MAP FST grp)
    (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH outer)+i)(SND p))grp)cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NF_CALLER] THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC[`outer:source_nest_hole list`;`n:kname`;`cty:kexpr`;`np:num`;
    `grp:(kname#kexpr)list`;`cs:(constant_val#num)list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_NF_TRACED = new_definition
 `source_nfTraced r env ctx css rootHoles entry <=>
   ?fuel prog hi us ds names holes cv nf crest ty u st ks nds body st'.
    source_nfCaller ctx css rootHoles prog hi us ds names holes cv nf /\
    entry=source_nestCtorNf ctx prog hi us ds cv nds body /\
    source_nameNodup(cv_lparams cv) /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
    source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st')))`;;
let SOURCE_NF_TRACED_CREATED = prove
 (`!r env ctx css rootHoles fuel prog hi us ds names holes cv nf crest ty u st ks nds body st'.
   source_nfCaller ctx css rootHoles prog hi us ds names holes cv nf /\
   source_nameNodup(cv_lparams cv) /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) ==>
   source_nfTraced r env ctx css rootHoles(source_nestCtorNf ctx prog hi us ds cv nds body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NF_TRACED] THEN
  MAP_EVERY EXISTS_TAC[`fuel:num`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;
    `st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_NF_TRACED_EXECUTED = prove
 (`!r env ctx css rootHoles entry. source_nfTraced r env ctx css rootHoles entry ==>
   source_nfExecution r env ctx entry`,
  REWRITE_TAC[SOURCE_NF_TRACED;SOURCE_NF_EXECUTION] THEN MESON_TAC[]);;
let source_nf_caller_theorems=[
 "SOURCE_NF_CALLER_ROOT",SOURCE_NF_CALLER_ROOT;
 "SOURCE_NF_CALLER_GROUP",SOURCE_NF_CALLER_GROUP;
 "SOURCE_NF_TRACED_CREATED",SOURCE_NF_TRACED_CREATED;
 "SOURCE_NF_TRACED_EXECUTED",SOURCE_NF_TRACED_EXECUTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF CALLER VERIFIED] %s\n%!" name)source_nf_caller_theorems;;
