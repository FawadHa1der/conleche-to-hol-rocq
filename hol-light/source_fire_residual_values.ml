(* The actual firing residual has the exact raw constructor return-index
   readings after substituting the executed argument list. *)
open Con_leche;;
open Source_iota;;
open Source_declared_index_values;;
open Source_former_parameters;;
let SOURCE_PI_RESIDUAL_INST_PIS = prove
 (`!args ty. source_piResidual args ty=source_instPisWith args ty`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_PI_RESIDUAL;SOURCE_INST_PIS_WITH];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_PI_RESIDUAL;SOURCE_INST_PIS_WITH]);;
let SOURCE_RESIDUAL_RAW_INDEX_VALUES = prove
 (`!cty n ps raw nf fs body args residual np name us d S cval env phi rho base.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_stripPis n cty=SOME(ps,raw) /\ source_stripPis nf raw=SOME(fs,body) /\
   LENGTH args=n+nf /\ ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_piResidual args cty=SOME residual /\ getAppFn body=EConst name us ==>
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(source_drop np(getAppArgs residual))=
   MAP(\a. interp S cval env a phi
    (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)base))(source_drop np(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ps:kexpr list)=n /\ LENGTH(fs:kexpr list)=nf /\
    cty=source_mkPis(APPEND ps fs)body` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD;SOURCE_MK_PIS_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_stripPis(LENGTH(args:kexpr list))cty=SOME(APPEND ps fs,body)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`APPEND(ps:kexpr list)fs`;`body:kexpr`]SOURCE_STRIP_MK_PIS) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`cty:kexpr`;`APPEND(ps:kexpr list)fs`;`body:kexpr`;`0`;`[]:kexpr list`;
    `body:kexpr`;`residual:kexpr`;`np:num`;`name:kname`;`us:klevel list`;`d:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`base:num->V`;`[]:V list`]
    SOURCE_SPECIALIZED_RAW_INDEX_VALUES) THEN
  REWRITE_TAC[LENGTH;SOURCE_STRIP_PIS;GSYM SOURCE_PI_RESIDUAL_INST_PIS;SOURCE_CONS_VALUES] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[REWRITE_RULE[LENGTH;SOURCE_MK_PIS]
    (SPEC `[]:kexpr list`SOURCE_READ_CTOR_RESULT_MK_PIS);SOURCE_DROP_MAP;GSYM MAP_o;o_DEF;GSYM SOURCE_READ_AT]);;
let source_fire_residual_values_theorems=["SOURCE_PI_RESIDUAL_INST_PIS",SOURCE_PI_RESIDUAL_INST_PIS;
 "SOURCE_RESIDUAL_RAW_INDEX_VALUES",SOURCE_RESIDUAL_RAW_INDEX_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FIRE RESIDUAL VALUES VERIFIED] %s\n%!" name)source_fire_residual_values_theorems;;
