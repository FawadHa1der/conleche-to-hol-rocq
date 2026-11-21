(* Binding provenance follows the actual normalization, Pi opening and
   parameter-prefix restriction used by the positivity derivation. *)
open Con_leche;;
open Source_variable_checked_spine;;
open Source_variable_key_context;;
open Source_retained_variable_context;;
open Source_container_type_frames;;
open Source_open_bindings;;
let SOURCE_POS_WHNF_BINDINGS = prove
 (`!S cval env phi r vars e w.
   source_callsSound S cval env phi r /\ source_boundVariables vars /\
   source_frame(LENGTH vars)e /\ source_knownVariables vars e /\
   source_call_whnf r env(LENGTH vars)e=INR w ==>
   source_frame(LENGTH vars)w /\ source_knownVariables vars w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_redClaim S cval env phi(LENGTH(vars:kexpr list))e w` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ASM_MESON_TAC[SOURCE_RED_CLAIM;SOURCE_KNOWN_SUB]]);;
let SOURCE_POS_OPEN_BINDINGS = prove
 (`!vars A B. source_boundVariables vars /\ source_frame(LENGTH vars)(EForall A B) /\
   source_knownVariables vars(EForall A B) ==>
   source_boundVariables(APPEND vars[EFVar(LENGTH vars)A]) /\
   source_frame(SUC(LENGTH vars))(source_inst1(EFVar(LENGTH vars)A)0 B) /\
   source_knownVariables(APPEND vars[EFVar(LENGTH vars)A])(source_inst1(EFVar(LENGTH vars)A)0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`1`;`EForall A B`;`vars:kexpr list`;`[EFVar(LENGTH(vars:kexpr list))A]`;
    `source_inst1(EFVar(LENGTH(vars:kexpr list))A)0 B`]SOURCE_OPEN_BINDINGS) THEN
  ASM_REWRITE_TAC[ONE;SOURCE_OPEN_PIS_FVARS;SOURCE_OPTION_MAP;FST;SND;ADD_CLAUSES]);;
let SOURCE_POS_PREFIX_ARGUMENT_BINDINGS = prove
 (`!vars extra w np.
   source_boundVariables(APPEND vars extra) /\
   source_frame(LENGTH(APPEND vars extra))w /\ source_knownVariables(APPEND vars extra)w /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=LENGTH vars)(source_take np(getAppArgs w)) ==>
   source_boundVariables vars /\
   ALL(\a. source_frame(LENGTH vars)a /\ source_knownVariables vars a)(source_take np(getAppArgs w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame(LENGTH(APPEND(vars:kexpr list)extra)))(getAppArgs w) /\
    ALL(source_knownVariables(APPEND vars extra))(getAppArgs w)` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`getAppArgs w`;`LENGTH(APPEND(vars:kexpr list)extra)`;`getAppFn w`]SOURCE_FRAME_MKAPPN) THEN
    MP_TAC(SPECL[`getAppArgs w`;`APPEND(vars:kexpr list)extra`;`getAppFn w`]SOURCE_KNOWN_APPLICATIONS) THEN
    ASM_REWRITE_TAC[MKAPPN_GETAPP] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame(LENGTH(vars:kexpr list)))(source_take np(getAppArgs w))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_ARGUMENT_FRAMES THEN EXISTS_TAC `LENGTH(APPEND(vars:kexpr list)extra)` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_knownVariables(APPEND(vars:kexpr list)extra))(source_take np(getAppArgs w))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_RULE_TAKE] THEN ASM_MESON_TAC[RULE_ALL_TAKE_DROP];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_BOUND_VARIABLE_PREFIX];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  ASM_MESON_TAC[ALL_MEM;SOURCE_KNOWN_VARIABLE_PREFIX]);;
let source_positivity_binding_steps_theorems=[
 "SOURCE_POS_WHNF_BINDINGS",SOURCE_POS_WHNF_BINDINGS;
 "SOURCE_POS_OPEN_BINDINGS",SOURCE_POS_OPEN_BINDINGS;
 "SOURCE_POS_PREFIX_ARGUMENT_BINDINGS",SOURCE_POS_PREFIX_ARGUMENT_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY BINDING STEPS VERIFIED] %s\n%!" name)source_positivity_binding_steps_theorems;;
