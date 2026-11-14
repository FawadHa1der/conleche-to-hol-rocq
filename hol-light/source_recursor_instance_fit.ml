(* Exact source universe instantiation and parameter specialization of the
   generated index telescope, including independence of the lower base. *)
open Con_leche;;
open Source_recursor_index_fit;;
open Source_specialized_raw_fields;;
open Source_raw_field_base;;
open Source_container_instance_telescope;;
let SOURCE_SPINE_FIT_SOURCE_LEVELS = prove
 (`!fs ks us S cval env phi rho xs. ALL(source_exprParams ks)fs /\ LENGTH ks=LENGTH us ==>
   (source_spineFit S cval env phi rho(MAP(source_instantiateLevels ks us)fs)xs <=>
    source_spineFit S cval env(Level_substFn phi ks us)rho fs xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_SPINE_FIT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_SIMP_TAC[MAP;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_INTERP_LEVELS]);;
let SOURCE_GENERATED_RAW_INDEX_BASE = prove
 (`!g c d fvs major ps raw fs body S cval env phi rho base indices.
   source_genMajor g c d=SOME(fvs,major) /\
   source_fvarRange(source_getDefault(source_genFormerTys g)c(EBVar 0))=0 /\
   source_bvarBound(source_getDefault(source_genFormerTys g)c(EBVar 0))=0 /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   source_stripPis(LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))
     (source_getDefault(source_genFormerTys g)c(EBVar 0))=SOME(ps,raw) /\
   source_stripPis(source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor))raw=SOME(fs,body) ==>
   (source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))indices <=>
    source_spineFit S cval env phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)
       (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))base)fs indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`;`ps:kexpr list`;
   `raw:kexpr`;`fs:kexpr list`;`body:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
   `phi:kname->num`;`rho:num->V`;`indices:V list`]SOURCE_GENERATED_RAW_INDEX_FIT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_getDefault(source_genFormerTys g)c(EBVar 0)`;
   `LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`;`ps:kexpr list`;`raw:kexpr`;
   `source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)`;`fs:kexpr list`;`body:kexpr`]
   SOURCE_STRIPPED_RAW_FIELD_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`MAP(\a. interp S cval env(source_readAt d a)phi rho)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`base:num->V`]SOURCE_RAW_FIELDS_BASE) THEN
  ASM_REWRITE_TAC[LENGTH_MAP] THEN DISCH_THEN(MP_TAC o SPEC `indices:V list`) THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERATED_INSTANCE_INDEX_FIT = prove
 (`!g c d fvs major cty ps fs s ks us S cval env phi rho base indices.
   source_genMajor g c d=SOME(fvs,major) /\ source_closedWithParams ks cty /\
   cty=source_mkPis ps(source_mkPis fs(ESort s)) /\ LENGTH ks=LENGTH us /\
   source_getDefault(source_genFormerTys g)c(EBVar 0)=source_instantiateLevels ks us cty /\
   LENGTH ps=LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   LENGTH fs=source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)
    (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)) ==>
   (source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))indices <=>
    source_spineFit S cval env(Level_substFn phi ks us)
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)
       (source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor)))base)fs indices)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_exprParams ks)fs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS;SOURCE_MK_PIS_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`;
   `MAP(source_instantiateLevels ks us)ps`;
   `source_mkPis(MAP(source_instantiateLevels ks us)fs)(source_instantiateLevels ks us(ESort s))`;
   `MAP(source_instantiateLevels ks us)fs`;`source_instantiateLevels ks us(ESort s)`;
   `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
   `base:num->V`;`indices:V list`]SOURCE_GENERATED_RAW_INDEX_BASE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL[`cty:kexpr`;`ks:kname list`;`us:klevel list`]SOURCE_INSTANTIATE_CLOSED) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      MP_TAC(SPECL[`cty:kexpr`;`ks:kname list`;`us:klevel list`]SOURCE_INSTANTIATE_CLOSED) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      SUBGOAL_THEN `LENGTH(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))=
       LENGTH(MAP(source_instantiateLevels ks us)ps)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[LENGTH_MAP];ASM_REWRITE_TAC[SOURCE_LEVELS_MK_PIS;SOURCE_STRIP_MK_PIS]];
      SUBGOAL_THEN `source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)=
       LENGTH(MAP(source_instantiateLevels ks us)fs)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[LENGTH_MAP];REWRITE_TAC[SOURCE_STRIP_MK_PIS]]];
    ASM_SIMP_TAC[SOURCE_SPINE_FIT_SOURCE_LEVELS]]);;
let source_recursor_instance_fit_theorems=[
 "SOURCE_SPINE_FIT_SOURCE_LEVELS",SOURCE_SPINE_FIT_SOURCE_LEVELS;
 "SOURCE_GENERATED_RAW_INDEX_BASE",SOURCE_GENERATED_RAW_INDEX_BASE;
 "SOURCE_GENERATED_INSTANCE_INDEX_FIT",SOURCE_GENERATED_INSTANCE_INDEX_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSOR INSTANCE FIT VERIFIED] %s\n%!" name)source_recursor_instance_fit_theorems;;
