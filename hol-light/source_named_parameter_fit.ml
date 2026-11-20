(* Graded slots of a nonpoint full application determine the original raw
   parameter-prefix fit, even when parameters are proof-valued. *)
open Con_leche;;
open Source_typed_index_spine;;
open Source_parameters;;
open Graded_kernel;;
let SOURCE_GRADED_PREFIX_FIT = prove
 (`!S cval env phi rho f args rest next out psi base fs body.
   SetTheory S /\ LENGTH args=LENGTH fs /\
   GradedDenoted S cval env(mkAppN f(APPEND args rest))phi rho /\
   ~(interp S cval env(mkAppN f(APPEND args rest))phi rho=st_pt S) /\
   st_mem S(interp S cval env f phi rho)(interp S next out(source_mkPis fs body)psi base) ==>
   source_spineFit S next out psi base fs(MAP(\a. interp S cval env a phi rho)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_SLOTS_TELESCOPE_FIT THEN
  MAP_EVERY EXISTS_TAC[`interp S cval env f phi rho`;`\r. interp S next out body psi r`] THEN
  ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_PI_FIELDS_READING] THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`APPEND(args:kexpr list)rest`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `env:kenv`;`phi:kname->num`;`rho:num->V`;`f:kexpr`]GRADED_SPINE_INV) THEN
    ASM_REWRITE_TAC[MAP_APPEND;SPINE_SLOTS_APPEND] THEN MESON_TAC[];
    MATCH_MP_TAC SPINE_APPS_NE_PT THEN
    EXISTS_TAC `MAP(\a. interp S cval env a phi rho)(rest:kexpr list)` THEN
    UNDISCH_TAC `~(interp S cval env(mkAppN f(APPEND args rest))phi rho=st_pt S)` THEN
    REWRITE_TAC[SPINE_INTERP_APPS;MAP_APPEND;SPINE_APPS_APPEND]]);;
let SOURCE_NAMED_PARAMETER_FIT = prove
 (`!S cval env phi rho n us ci fs body args rest base.
   SetTheory S /\ EnvModel_pred S env cval /\ Env_find env n=SOME ci /\
   LENGTH us=LENGTH(cv_lparams(toConstantVal ci)) /\ cv_type(toConstantVal ci)=source_mkPis fs body /\
   LENGTH args=LENGTH fs /\ GradedDenoted S cval env(mkAppN(EConst n us)(APPEND args rest))phi rho /\
   ~(interp S cval env(mkAppN(EConst n us)(APPEND args rest))phi rho=st_pt S) ==>
   source_spineFit S cval env(Level_substFn phi(cv_lparams(toConstantVal ci))us)base fs
    (MAP(\a. interp S cval env a phi rho)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_GRADED_PREFIX_FIT THEN
  MAP_EVERY EXISTS_TAC[`EConst n us`;`rest:kexpr list`;`body:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`n:kname`;`ci:constant_info`;
    `phi:kname->num`;`base:num->V`;`us:klevel list`]EM_TYPE_OK) THEN
  ASM_REWRITE_TAC[INTERP_INSTL] THEN ASM_SIMP_TAC[INTERP_ECONST_SOME] THEN MESON_TAC[]);;
let source_named_parameter_fit_theorems=[
 "SOURCE_GRADED_PREFIX_FIT",SOURCE_GRADED_PREFIX_FIT;
 "SOURCE_NAMED_PARAMETER_FIT",SOURCE_NAMED_PARAMETER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NAMED PARAMETER FIT VERIFIED] %s\n%!" name)source_named_parameter_fit_theorems;;
