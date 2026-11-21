(* Actual source bindings supply the full checker context of every key
   argument; no separately postulated semantic leaf typing is needed. *)
open Con_leche;;
open Source_variable_key_context;;
open Source_semantic_services;;
let SOURCE_VARIABLE_BOUND_IOTA = prove
 (`!S cval env phi rho vars e.
   source_boundVariables vars /\ source_knownVariables vars e /\ source_frame(LENGTH vars)e /\
   GSat S cval env(source_variableContext vars)phi rho ==>
   source_iotaGood S cval env phi(LENGTH vars)(source_variableContext vars)rho e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_exactBindings(LENGTH(vars:kexpr list))(source_variableContext vars)e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_VARIABLE_EXACT_BINDINGS];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_IOTA_GOOD] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_EXACT_BINDINGS_CONTEXT;SOURCE_CTXOK;SOURCE_VARIABLE_CONTEXT_LENGTH;SOURCE_EXACT_BINDINGS_LEAVES]);;
let SOURCE_VARIABLE_CHECKED_READING = prove
 (`!S cval env phi rho vars r e ty.
   source_callsSound S cval env phi r /\ source_boundVariables vars /\
   source_knownVariables vars e /\ source_frame(LENGTH vars)e /\
   GSat S cval env(source_variableContext vars)phi rho /\
   source_call_infer r env(LENGTH vars)e=INR ty ==>
   GradedDenoted S cval env(source_readAt(LENGTH vars)e)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi(LENGTH(vars:kexpr list))(source_variableContext vars)rho e`
   ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_VARIABLE_BOUND_IOTA THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`LENGTH(vars:kexpr list)`;
    `e:kexpr`;`ty:kexpr`;`source_variableContext vars`;`rho:num->V`]SOURCE_FULL_AT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND;SOURCE_IOTA_GOOD];MESON_TAC[]]);;
let SOURCE_VARIABLE_CHECKED_ARGUMENTS = prove
 (`!S cval env phi rho vars r n us args ty.
   source_callsSound S cval env phi r /\ source_boundVariables vars /\
   ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)args /\
   GSat S cval env(source_variableContext vars)phi rho /\
   source_call_infer r env(LENGTH vars)(mkAppN(EConst n us)args)=INR ty ==>
   ALL(\a. GradedDenoted S cval env(source_readAt(LENGTH vars)a)phi rho)args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt(LENGTH(vars:kexpr list))(mkAppN(EConst n us)args))phi rho`
   ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_VARIABLE_CHECKED_READING THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`ty:kexpr`] THEN
    ASM_REWRITE_TAC[SOURCE_KNOWN_APPLICATIONS;SOURCE_FRAME_MKAPPN;SOURCE_FRAME_CONSTANT] THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SOURCE_KNOWN_VARIABLES;SOURCE_FVARLEAVES;MEM];ASM_MESON_TAC[ALL_MEM]];
      ASM_MESON_TAC[ALL_MEM]];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP(source_readAt(LENGTH(vars:kexpr list)))(args:kexpr list)`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`EConst n us`]
    GRADED_SPINE_INV) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env(source_readAt(LENGTH(vars:kexpr list))(mkAppN(EConst n us)args))phi rho` THEN
    REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN];
    REWRITE_TAC[ALL_MAP;o_DEF] THEN MESON_TAC[]]);;
let source_variable_checked_spine_theorems=[
 "SOURCE_VARIABLE_BOUND_IOTA",SOURCE_VARIABLE_BOUND_IOTA;
 "SOURCE_VARIABLE_CHECKED_READING",SOURCE_VARIABLE_CHECKED_READING;
 "SOURCE_VARIABLE_CHECKED_ARGUMENTS",SOURCE_VARIABLE_CHECKED_ARGUMENTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE VARIABLE CHECKED SPINE VERIFIED] %s\n%!" name)source_variable_checked_spine_theorems;;
