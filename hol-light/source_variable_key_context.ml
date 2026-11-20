(* The executed container scope guard recovers its actual retained source
   context and parameter gradings below the current field-local binders. *)
open Con_leche;;
open Source_variable_type_context;;
open Source_retained_variable_context;;
open Source_known_variables;;
open Source_former_parameters;;
open Source_recursive_frame_shift;;
open Source_recursive_frame_access;;
let SOURCE_KNOWN_APPLICATIONS = prove
 (`!args vars f. source_knownVariables vars(mkAppN f args) <=>
   source_knownVariables vars f /\ ALL(source_knownVariables vars)args`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[mkAppN;SOURCE_KNOWN_APP;ALL] THEN MESON_TAC[]);;
let SOURCE_RETAINED_GRADED_DROP = prove
 (`!S cval env phi d n e rho. source_frame d e ==>
   (GradedDenoted S cval env(source_readAt(d+n)e)phi rho <=>
    GradedDenoted S cval env(source_readAt d e)phi(source_dropFrame n rho))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_ADD;LE_0;SOURCE_WSCOPED_RANGE;GRADED_LIFTN;SOURCE_DROP_FRAME_SHIFT]);;
let SOURCE_VARIABLE_KEY_CONTEXT = prove
 (`!S cval env phi rho vars n us ds indices hi k.
   source_variableTypeAt S cval env phi rho vars(mkAppN(EConst n us)(APPEND ds indices)) /\
   LENGTH vars=hi+k /\ ALL(source_frame hi)ds ==>
   LENGTH(source_take hi vars)=hi /\ source_boundVariables(source_take hi vars) /\
   GSat S cval env(source_variableContext(source_take hi vars))phi(source_dropFrame k rho) /\
   ALL(\a. source_knownVariables(source_take hi vars)a /\
    source_iotaGood S cval env phi hi(source_variableContext(source_take hi vars))(source_dropFrame k rho)a /\
    GradedDenoted S cval env(source_readAt hi a)phi(source_dropFrame k rho))ds`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_VARIABLE_TYPE_AT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(source_take hi(vars:kexpr list))=hi /\ LENGTH(source_drop hi vars)=k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;LE_ADD;SOURCE_DROP_LENGTH;ADD_SUB2];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_knownVariables vars)ds` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_KNOWN_APPLICATIONS;ALL_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. GradedDenoted S cval env(source_readAt(hi+k)a)phi rho)ds` ASSUME_TAC THENL
   [MP_TAC(SPECL[`APPEND(MAP(source_readAt(hi+k))(ds:kexpr list))(MAP(source_readAt(hi+k))indices)`;
      `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst n us`]GRADED_SPINE_INV) THEN
    REWRITE_TAC[ALL_APPEND;ALL_MAP;o_DEF] THEN ANTS_TAC THENL
     [UNDISCH_TAC `source_gradedTy S cval env phi rho(source_readAt(LENGTH(vars:kexpr list))(mkAppN(EConst n us)(APPEND ds indices)))` THEN
      ASM_REWRITE_TAC[SOURCE_GRADEDTY;SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;MAP_APPEND] THEN MESON_TAC[];
      MESON_TAC[]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_BOUND_VARIABLE_PREFIX THEN EXISTS_TAC `source_drop hi(vars:kexpr list)` THEN ASM_REWRITE_TAC[SOURCE_TAKE_DROP];
    MP_TAC(SPECL[`source_take hi(vars:kexpr list)`;`source_drop hi(vars:kexpr list)`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_VARIABLE_CONTEXT_PREFIX_GSAT) THEN
    ASM_REWRITE_TAC[SOURCE_TAKE_DROP];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_knownVariables vars a /\ source_frame hi a /\
    GradedDenoted S cval env(source_readAt(hi+k)a)phi rho` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
  MP_TAC(SPECL[`source_take hi(vars:kexpr list)`;`source_drop hi(vars:kexpr list)`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`a:kexpr`]SOURCE_RETAINED_VARIABLE_IOTA) THEN
  ASM_REWRITE_TAC[SOURCE_TAKE_DROP] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_KNOWN_VARIABLE_PREFIX THEN EXISTS_TAC `source_drop hi(vars:kexpr list)` THEN ASM_REWRITE_TAC[SOURCE_TAKE_DROP];
    ASM_MESON_TAC[];
    ASM_MESON_TAC[SOURCE_RETAINED_GRADED_DROP]]);;
let source_variable_key_context_theorems=[
 "SOURCE_KNOWN_APPLICATIONS",SOURCE_KNOWN_APPLICATIONS;
 "SOURCE_RETAINED_GRADED_DROP",SOURCE_RETAINED_GRADED_DROP;
 "SOURCE_VARIABLE_KEY_CONTEXT",SOURCE_VARIABLE_KEY_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE VARIABLE KEY CONTEXT VERIFIED] %s\n%!" name)source_variable_key_context_theorems;;
