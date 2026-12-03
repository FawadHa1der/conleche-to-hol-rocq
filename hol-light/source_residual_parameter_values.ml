(* Checked raw return parameters retain their original runtime values
   after the actual constructor residual substitution. *)
open Con_leche;;
open Source_fire_residual_values;;
open Source_prefix_values;;
open Source_rule_split;;
let SOURCE_STRUCT_PS_VALUES = prove
 (`!S cval env phi base values xs np. LENGTH(values:V list)=np ==>
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues values base)))
    (source_structPsAt(LENGTH xs)np)=values`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues values base)))
    (source_structPsAt(LENGTH xs)np)=
   list_of_seq(\i. source_consValues xs(source_consValues values base)((np+LENGTH xs)-1-i))np` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_STRUCT_PS;LIST_EQ;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[EL_MAP;LENGTH_MAP;LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ;interp;I_THM] THEN
    ASM_SIMP_TAC[SOURCE_OFFSET_ADD;ADD_SYM];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_PREFIX_PARAMETER_VALUES THEN ASM_REWRITE_TAC[]);;
let SOURCE_RESIDUAL_RAW_PARAMETER_VALUES = prove
 (`!cty np ps raw nf fs body args residual name us d S cval env phi rho.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_stripPis np cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   LENGTH args=np+nf /\ ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_piResidual args cty=SOME residual /\ getAppFn body=EConst name us /\
   source_take np(getAppArgs body)=source_structPsAt nf np ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take np(getAppArgs residual))=
    MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take np args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cty:kexpr`;`np:num`;`ps:kexpr list`;`raw:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;
    `args:kexpr list`;`residual:kexpr`;`0`;`name:kname`;`us:klevel list`;`d:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`rho:num->V`]
    SOURCE_RESIDUAL_RAW_INDEX_VALUES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[SOURCE_DROP_ZERO] THEN DISCH_THEN(MP_TAC o AP_TERM `source_take np:V list->V list`) THEN
  ASM_REWRITE_TAC[SOURCE_TAKE_MAP] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `LENGTH(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take np args))=np /\
   LENGTH(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop np args))=nf /\
   MAP(\a. interp S cval env(source_readAt d a)phi rho)args=
    APPEND(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take np args))
     (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop np args))` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`args:kexpr list`;`np:num`;`nf:num`]SOURCE_RULE_SPLIT_COUNTS) THEN
    ASM_REWRITE_TAC[SOURCE_RULE_TAKE;SOURCE_RULE_DROP;LENGTH_MAP;GSYM MAP_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `MAP(\a. interp S cval env(source_readAt d a)phi rho)args=
    APPEND(MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take np args))
     (MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop np args))`] THEN
  REWRITE_TAC[SOURCE_CONS_VALUES_APPEND] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_take np args)`;
    `MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop np args)`;`np:num`]SOURCE_STRUCT_PS_VALUES) THEN
  ASM_REWRITE_TAC[]);;
let source_residual_parameter_values_theorems=["SOURCE_STRUCT_PS_VALUES",SOURCE_STRUCT_PS_VALUES;
 "SOURCE_RESIDUAL_RAW_PARAMETER_VALUES",SOURCE_RESIDUAL_RAW_PARAMETER_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RESIDUAL PARAMETER VALUES VERIFIED] %s\n%!" name)source_residual_parameter_values_theorems;;
