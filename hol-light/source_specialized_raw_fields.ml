(* Exact raw-field fitting for the executed source specialization, before
   an arbitrary later caller chooses how to open the field telescope. *)
open Con_leche;;
open Source_declared_field_fit;;
open Source_raw_field_base;;
let SOURCE_STRIPPED_RAW_FIELD_BOUNDS = prove
 (`!cty n ps raw nf fs body. source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_stripPis n cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) ==>
   LENGTH ps=n /\ LENGTH fs=nf /\ source_rawTelescopeBounds 0 n fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  MP_TAC(SPECL[`nf:num`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`0`]SOURCE_PARAMETER_TAIL_FIELD_BOUNDS) THEN
  ASM_REWRITE_TAC[LE_0]);;
let SOURCE_SPECIALIZED_RAW_FIELDS_FIT = prove
 (`!args cty ps raw fs body declared nf d S cval env phi rho xs.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_stripPis(LENGTH args)cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   source_instPisWith args cty=SOME declared ==>
   (source_spineFit S cval env phi rho(source_readCtorFields d nf declared)xs <=>
    source_spineFit S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`LENGTH(args:kexpr list)`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  MP_TAC(SPECL[`nf:num`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`]SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_mkPis ps(source_mkPis fs body)=cty` ASSUME_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields d nf declared=source_closedFields d 0(source_specializeFields args fs)` SUBST1_TAC THENL
   [MP_TAC(SPECL[`args:kexpr list`;`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`declared:kexpr`;`d:num`]
     SOURCE_SPECIALIZED_CTOR_FIELDS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawTelescopeBounds d(LENGTH(args:kexpr list))fs /\
   source_rawTelescopeBounds 0(LENGTH(args:kexpr list))fs` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL[`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`d:num`]SOURCE_PARAMETER_TAIL_FIELD_BOUNDS);
      MP_TAC(SPECL[`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`0`]SOURCE_PARAMETER_TAIL_FIELD_BOUNDS)] THEN
    ASM_REWRITE_TAC[LE_0];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`fs:kexpr list`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]SOURCE_SPECIALIZED_FIELDS_FIT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_closedFields d(LENGTH(args:kexpr list))fs=fs` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FIELDS_ZERO_RANGE THEN EXISTS_TAC `LENGTH(args:kexpr list)` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;
let SOURCE_SPECIALIZED_RAW_FIELDS_BASE = prove
 (`!args cty ps raw fs body declared nf d S cval env phi rho base xs.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_stripPis(LENGTH args)cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   source_instPisWith args cty=SOME declared ==>
   (source_spineFit S cval env phi rho(source_readCtorFields d nf declared)xs <=>
    source_spineFit S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)base)fs xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`;
   `declared:kexpr`;`nf:num`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rho:num->V`;`xs:V list`]SOURCE_SPECIALIZED_RAW_FIELDS_FIT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`cty:kexpr`;`LENGTH(args:kexpr list)`;`ps:kexpr list`;`raw:kexpr`;`nf:num`;
   `fs:kexpr list`;`body:kexpr`]SOURCE_STRIPPED_RAW_FIELD_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`MAP(\a. interp S cval env(source_readAt d a)phi rho)(args:kexpr list)`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`base:num->V`]
   SOURCE_RAW_FIELDS_BASE) THEN ASM_REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN(MP_TAC o SPEC `xs:V list`) THEN
  ASM_REWRITE_TAC[]);;
let source_specialized_raw_fields_theorems=[
 "SOURCE_STRIPPED_RAW_FIELD_BOUNDS",SOURCE_STRIPPED_RAW_FIELD_BOUNDS;
 "SOURCE_SPECIALIZED_RAW_FIELDS_FIT",SOURCE_SPECIALIZED_RAW_FIELDS_FIT;
 "SOURCE_SPECIALIZED_RAW_FIELDS_BASE",SOURCE_SPECIALIZED_RAW_FIELDS_BASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPECIALIZED RAW FIELDS VERIFIED] %s\n%!" name)source_specialized_raw_fields_theorems;;
