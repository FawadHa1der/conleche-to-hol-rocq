(* Arbitrary satisfying root-hole values inherit the actual instantiated
   annotation's frozen telescope. This does not require a recursive-call
   fit or an equality between arbitrary hole values and named formers. *)
open Con_leche;;
open Source_root_instantiated_type_reading;;
open Source_bound_variable_membership;;
open Source_candidate_hole_prefix;;
open Source_block_telescope;;
let SOURCE_ROOT_INSTANCE_HEAD_MEMBER = prove
 (`!S D env cval phi m name cv caps args ty vars sigma d xs candidate depth slot base.
   source_lfpFormerEntry D env m name cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH args=LENGTH(source_lfpParams D) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_instPisWith args(cv_type cv)=SOME ty /\
   LENGTH vars=d /\ source_boundVariables vars /\ source_nthOption vars slot=SOME(EFVar slot ty) /\
   GSat S cval env(source_variableContext vars)phi sigma /\
   depth=d+LENGTH xs /\ candidate=source_consValues xs sigma ==>
   st_mem S(candidate(depth-1-slot))
    (interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)args)base))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `slot<d` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nthOption vars slot=SOME(EFVar slot ty)`) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN;ASSUME `LENGTH(vars:kexpr list)=d`] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`sigma:num->V`;
   `vars:kexpr list`;`slot:num`;`ty:kexpr`]SOURCE_BOUND_VARIABLE_VALUE_MEMBER) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[ASSUME `LENGTH(vars:kexpr list)=d`] THEN DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `m:num`;`name:kname`;`cv:constant_val`;`caps:ind_caps`;`args:kexpr list`;`ty:kexpr`;`d:num`;
   `phi:kname->num`;`sigma:num->V`;`base:num->V`]SOURCE_ROOT_INSTANCE_TYPE_READING) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  REWRITE_TAC[ASSUME `candidate=source_consValues xs sigma`;ASSUME `depth=d+LENGTH(xs:V list)`] THEN
  ASM_SIMP_TAC[SOURCE_HOLE_PREFIX_VALUE] THEN
  REWRITE_TAC[GSYM(ASSUME `interp S cval env(source_readAt d ty)phi sigma=
    interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))phi
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi sigma)(args:kexpr list))base)`)] THEN
  FIRST_ASSUM ACCEPT_TAC);;
let source_root_instantiated_hole_head_theorems=["SOURCE_ROOT_INSTANCE_HEAD_MEMBER",SOURCE_ROOT_INSTANCE_HEAD_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT INSTANTIATED HOLE HEAD VERIFIED] %s\n%!" name)source_root_instantiated_hole_head_theorems;;
