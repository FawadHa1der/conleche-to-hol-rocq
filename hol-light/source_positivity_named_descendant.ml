(* A normalized named leaf denotes the carrier at the exact descendant
   valuation, including the actual stack reset performed on cache reuse. *)
open Con_leche;;
open Source_named_leaf_carrier;;
open Source_positivity_descendant_key_frame;;
open Source_recursive_frame_shift;;
open Source_positivity_tree;;
let SOURCE_POS_NAMED_DESCENDANT_CARRIER = prove
 (`!S N D env cval m n cv caps phi r ctx base prog parentUs us ds grp psi params X sigma u
    leaf np ys rho candidate hi tau keyframe.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S N env cval /\
   source_lfpConstructorDomains S N env /\ source_lfpCtorSyntax N env /\ source_lfpCtorResults N env /\
   source_lfpFormerEntry N env m n cv caps /\ source_nthOption(source_lfpNames N)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues N)(source_lfpFrozenEnv N)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ np=LENGTH(source_lfpParams N) /\
   getAppFn leaf=EConst n us /\ LENGTH(getAppArgs leaf)=np+LENGTH(source_lfpIndices N m) /\
   source_posNodeFrame r env ctx u /\ source_posNodeBindings ctx base u /\
   source_posOcc u=source_posGroupStack ctx prog parentUs ds(grp:(kname#kexpr)list) /\
   source_posKey u=SourceNestKey n us(source_take np(getAppArgs leaf)) /\
   rho=source_consValues(source_lfpGroupValues S D psi params X grp)sigma /\
   candidate=source_consValues ys rho /\ hi=source_hiAt ctx(LENGTH prog)+LENGTH grp /\
   tau=(if source_posAnc u=[] then source_dropFrame(LENGTH prog)sigma else rho) /\
   keyframe=source_groupKeyFrame S cval env phi(source_hiAt ctx(LENGTH(source_posAnc u)))
    (source_keyArgs(source_posKey u))tau /\
   ALL(source_frame hi)(source_take np(getAppArgs leaf)) /\
   source_framedTypeAt S cval env phi candidate(hi+LENGTH ys)leaf ==>
   source_lfpParamSat S N(Level_substFn phi(cv_lparams cv)us)keyframe /\
   st_mem S(source_tupW S(source_lfpIndexLevel N(Level_substFn phi(cv_lparams cv)us)m)
    (MAP(\a. interp S cval env(source_readAt(hi+LENGTH ys)a)phi candidate)(source_drop np(getAppArgs leaf))))
    (source_lfpIndexSpace S N(Level_substFn phi(cv_lparams cv)us)keyframe m) /\
   interp S cval env(source_readAt(hi+LENGTH ys)leaf)phi candidate=
    st_app S(source_lfpCarrier S N(Level_substFn phi(cv_lparams cv)us)keyframe m)
     (source_tupW S(source_lfpIndexLevel N(Level_substFn phi(cv_lparams cv)us)m)
      (MAP(\a. interp S cval env(source_readAt(hi+LENGTH ys)a)phi candidate)(source_drop np(getAppArgs leaf))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_groupKeyFrame S cval env phi hi(source_take np(getAppArgs leaf))
   (source_dropFrame(LENGTH(ys:V list))candidate)=keyframe` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `r:source_calls`;`ctx:source_nest_ctx`;`base:kexpr list`;`prog:source_nest_hole list`;
     `parentUs:klevel list`;`ds:kexpr list`;`grp:(kname#kexpr)list`;`D:source_lfp_datum`;
     `psi:kname->num`;`params:num->V`;`X:num->V`;`sigma:num->V`;`u:source_pos_tree`]
     SOURCE_POS_DESCENDANT_KEY_FRAME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_DROP_FRAME_CONS;SOURCE_KEYARGS];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`N:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`phi:kname->num`;`candidate:num->V`;`us:klevel list`;
   `leaf:kexpr`;`np:num`;`hi:num`;`LENGTH(ys:V list)`]SOURCE_NAMED_LEAF_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[]]);;
let source_positivity_named_descendant_theorems=[
 "SOURCE_POS_NAMED_DESCENDANT_CARRIER",SOURCE_POS_NAMED_DESCENDANT_CARRIER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NAMED DESCENDANT VERIFIED] %s\n%!" name)source_positivity_named_descendant_theorems;;
