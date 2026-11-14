(* Exact original return-index readings after arbitrary actual parameter
   specialization and reopening at the generated prefix depth. *)
open Con_leche;;
open Source_raw_result_values;;
open Source_crest_parameters;;
let SOURCE_CLOSED_RETURN_VALUES = prove
 (`!e np d k S cval env phi rho. source_fvarRange e=0 ==>
   MAP(\a. interp S cval env(source_closeN d k a)phi rho)(source_drop np(getAppArgs e))=
   MAP(\a. interp S cval env a phi rho)(source_drop np(getAppArgs e))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fvarRange a=0` ASSUME_TAC THENL
   [MP_TAC(SPECL[`e:kexpr`;`0`]SOURCE_APP_ARGS_RANGE) THEN ASM_REWRITE_TAC[LE_0] THEN
    ASM_MESON_TAC[ALL_MEM;LE;SOURCE_TAKE_DROP;MEM_APPEND];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_CLOSE_NO_FVARS]);;
let SOURCE_SPECIALIZED_RAW_INDEX_VALUES = prove
 (`!args cty ps raw nf fs body declared np name us d S cval env phi rho base xs.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_stripPis(LENGTH args)cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   source_instPisWith args cty=SOME declared /\ getAppFn body=EConst name us /\ LENGTH(xs:V list)=nf ==>
   MAP(\a. interp S cval env a phi(source_consValues xs rho))(source_drop np(source_readCtorResults d nf declared))=
   MAP(\a. interp S cval env a phi
     (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)base)))
     (source_drop np(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cty:kexpr`;`LENGTH(args:kexpr list)`;`ps:kexpr list`;`raw:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`]
   SOURCE_STRIPPED_RAW_RESULT_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_mkPis ps(source_mkPis fs body)=cty` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`ps:kexpr list`;`fs:kexpr list`;`body:kexpr`;`declared:kexpr`;`np:num`;
   `name:kname`;`us:klevel list`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`xs:V list`]
   SOURCE_SPECIALIZED_CTOR_INDEX_VALUES) THEN ASM_REWRITE_TAC[LE_0] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL[`body:kexpr`;`np:num`;`d:num`;`LENGTH(args:kexpr list)+nf`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)rho)`]
   SOURCE_CLOSED_RETURN_VALUES) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`body:kexpr`;`MAP(\a. interp S cval env(source_readAt d a)phi rho)(args:kexpr list)`;`xs:V list`;`np:num`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`base:num->V`]
   SOURCE_RAW_RETURN_VALUES_BASE) THEN ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[]);;
let SOURCE_DECLARED_RETURN_INDEX_VALUES = prove
 (`!args cty ps raw nf fs body declared fvs result np name us d S cval env phi rho base xs.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_stripPis(LENGTH args)cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   source_instPisWith args cty=SOME declared /\ source_openPisAtFvars nf declared d=SOME(fvs,result) /\
   getAppFn body=EConst name us /\ LENGTH(xs:V list)=nf ==>
   MAP(\a. interp S cval env(source_readAt(d+nf)a)phi(source_consValues xs rho))(source_drop np(getAppArgs result))=
   MAP(\a. interp S cval env a phi
     (source_consValues xs(source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)base)))
     (source_drop np(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange declared<=d /\ source_bvarBound declared=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INST_PIS_SCOPED THEN MAP_EVERY EXISTS_TAC[`args:kexpr list`;`cty:kexpr`] THEN ASM_REWRITE_TAC[LE_0];ALL_TAC] THEN
  MP_TAC(SPECL[`nf:num`;`declared:kexpr`;`d:num`;`fvs:kexpr list`;`result:kexpr`]SOURCE_OPENED_CTOR_RESULTS_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`args:kexpr list`;`cty:kexpr`;`ps:kexpr list`;`raw:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;
   `declared:kexpr`;`np:num`;`name:kname`;`us:klevel list`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`base:num->V`;`xs:V list`]SOURCE_SPECIALIZED_RAW_INDEX_VALUES) THEN
  ASM_REWRITE_TAC[SOURCE_DROP_MAP;GSYM MAP_o;o_DEF]);;
let source_declared_index_values_theorems=[
 "SOURCE_CLOSED_RETURN_VALUES",SOURCE_CLOSED_RETURN_VALUES;
 "SOURCE_SPECIALIZED_RAW_INDEX_VALUES",SOURCE_SPECIALIZED_RAW_INDEX_VALUES;
 "SOURCE_DECLARED_RETURN_INDEX_VALUES",SOURCE_DECLARED_RETURN_INDEX_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE DECLARED INDEX VALUES VERIFIED] %s\n%!" name)source_declared_index_values_theorems;;
