(* Exact parameter specialization transfers N2 domain equality to the raw
   stored index telescope. Bases beneath the actual common parameters are
   irrelevant, so the source key frame retains its real dropped outer frame. *)
open Con_leche;;
open Source_container_index_substitution;;
open Source_specialized_raw_fields;;
let SOURCE_TELE_EQ_RAW_AGREE = prove
 (`!fs n S cval env phi rho rho' sigma sigma'. source_rawTelescopeBounds 0 n fs /\
   (!i. i<n ==> rho i=sigma i) /\ (!i. i<n ==> rho' i=sigma' i) ==>
   (source_teleEq S cval env phi rho rho' fs <=> source_teleEq S cval env phi sigma sigma' fs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_TELE_EQ];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RAW_TELESCOPE_BOUNDS;LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env h phi rho=interp S cval env h phi sigma /\
    interp S cval env h phi rho'=interp S cval env h phi sigma'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTERP_CLOSED THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_CLOSED_BOUND_LEGACY THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_TELE_EQ] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x:V. source_teleEq S cval env phi(vpush x rho)(vpush x rho')t <=>
    source_teleEq S cval env phi(vpush x sigma)(vpush x sigma')t` ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC n` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SOURCE_PUSH_AGREE_BELOW THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;
let SOURCE_TELE_EQ_RAW_BASE = prove
 (`!fs ps qs S cval env phi rho rho' base base'.
   source_rawTelescopeBounds 0(LENGTH ps)fs /\ LENGTH qs=LENGTH ps ==>
   (source_teleEq S cval env phi(source_consValues ps rho)(source_consValues qs rho')fs <=>
    source_teleEq S cval env phi(source_consValues ps base)(source_consValues qs base')fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TELE_EQ_RAW_AGREE THEN
  EXISTS_TAC `LENGTH(ps:V list)` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`ps:V list`;`0`;`rho:num->V`;`base:num->V`]SOURCE_CONS_AGREE_BELOW);
    MP_TAC(SPECL[`qs:V list`;`0`;`rho':num->V`;`base':num->V`]SOURCE_CONS_AGREE_BELOW)] THEN
  ASM_REWRITE_TAC[LT;ADD_CLAUSES]);;
let SOURCE_TELE_EQ_SPECIALIZED_RAW = prove
 (`!args cty ps raw fs body declared nf d S cval env phi rho rho'.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_stripPis(LENGTH args)cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   source_instPisWith args cty=SOME declared ==>
   (source_teleEq S cval env phi rho rho'(source_readCtorFields d nf declared) <=>
    source_teleEq S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho')args)rho')fs)`,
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
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`rho':num->V`]SOURCE_TELE_EQ_SPECIALIZED) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_closedFields d(LENGTH(args:kexpr list))fs=fs` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FIELDS_ZERO_RANGE THEN EXISTS_TAC `LENGTH(args:kexpr list)` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;
let SOURCE_TELE_EQ_SPECIALIZED_RAW_BASE = prove
 (`!args cty ps raw fs body declared nf d S cval env phi rho rho' base base'.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_stripPis(LENGTH args)cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   source_instPisWith args cty=SOME declared ==>
   (source_teleEq S cval env phi rho rho'(source_readCtorFields d nf declared) <=>
    source_teleEq S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)base)
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho')args)base')fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`;
   `declared:kexpr`;`nf:num`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rho:num->V`;`rho':num->V`]SOURCE_TELE_EQ_SPECIALIZED_RAW) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`cty:kexpr`;`LENGTH(args:kexpr list)`;`ps:kexpr list`;`raw:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`]
   SOURCE_STRIPPED_RAW_FIELD_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`MAP(\a. interp S cval env(source_readAt d a)phi rho)(args:kexpr list)`;
   `MAP(\a. interp S cval env(source_readAt d a)phi rho')(args:kexpr list)`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`rho':num->V`;
   `base:num->V`;`base':num->V`]SOURCE_TELE_EQ_RAW_BASE) THEN
  ASM_REWRITE_TAC[LENGTH_MAP]);;
let source_container_raw_indices_theorems=[
 "SOURCE_TELE_EQ_RAW_AGREE",SOURCE_TELE_EQ_RAW_AGREE;
 "SOURCE_TELE_EQ_RAW_BASE",SOURCE_TELE_EQ_RAW_BASE;
 "SOURCE_TELE_EQ_SPECIALIZED_RAW",SOURCE_TELE_EQ_SPECIALIZED_RAW;
 "SOURCE_TELE_EQ_SPECIALIZED_RAW_BASE",SOURCE_TELE_EQ_SPECIALIZED_RAW_BASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER RAW INDICES VERIFIED] %s\n%!" name)source_container_raw_indices_theorems;;
