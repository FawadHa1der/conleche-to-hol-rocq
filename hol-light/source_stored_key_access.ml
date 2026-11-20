(* Transport the proved stored-carrier occurrence witnesses to the actual
   normalized named field, retaining exact index readings and binder shifts. *)
open Con_leche;;
open Source_stored_key_reading;;
open Source_nested_telescope_context;;
open Source_stored_joint_carrier;;
open Source_hole_spines;;
let SOURCE_KEY_VALID = new_definition
 `source_keyValid k rel sigma <=> ?rho rho'. rel rho rho' /\
   (sigma=source_dropFrame k rho \/ sigma=source_dropFrame k rho')`;;
let SOURCE_KEY_VALID_PAIR = prove
 (`!k rel rho rho'. rel rho rho' ==> source_keyValid k rel(source_dropFrame k rho) /\
    source_keyValid k rel(source_dropFrame k rho')`,
  REWRITE_TAC[SOURCE_KEY_VALID] THEN MESON_TAC[]);;
let SOURCE_LFP_KEY_FIELD_ACCESS = prove
 (`!S D env cval m n cv caps phi us ds indices hi k rel q bound w.
   SetTheory S /\ EnvModel_pred S env cval /\ source_lfpFormerRecord S D env cval /\
   source_lfpConstructorDomains S D env /\ source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   LENGTH us=LENGTH(cv_lparams cv) /\ LENGTH ds=LENGTH(source_lfpParams D) /\ LENGTH indices=LENGTH(source_lfpIndices D m) /\
   ALL(source_frame hi)ds /\ source_nestedTypedOn S cval env phi rel(hi+k)(mkAppN(EConst n us)(APPEND ds indices)) /\
   ALL(source_constOn S cval env phi rel)(MAP(source_readAt(hi+k))indices) /\
   (!sigma idx x. source_keyValid k rel sigma /\
    st_mem S idx(source_lfpIndexSpace S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds sigma)m) /\
    st_mem S x(st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds sigma)m)idx) ==>
    ?b g:V->num#V list#V. c_subset(st_core S)b(bound sigma) /\
     (!z. st_mem S z b ==> source_occAdm q(g z) /\ source_occHolds S sigma(g z)) /\
     (!sigma'. source_dropRel k rel sigma sigma' /\ source_keyValid k rel sigma' /\
       (!z. st_mem S z b ==> source_occHolds S sigma'(g z)) ==>
       st_mem S x(st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds sigma')m)idx))) ==>
   source_fieldAcc S cval env phi w(source_raiseOccurrence k q)rel(\rho. bound(source_dropFrame k rho))
    (source_readAt(hi+k)(mkAppN(EConst n us)(APPEND ds indices)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FIELD_ACC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho0:num->V`] THEN DISCH_TAC THEN X_GEN_TAC `x:V` THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(hi+k)(mkAppN(EConst n us)(APPEND ds indices))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `phi:kname->num`;`rho:num->V`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`hi:num`;`k:num`]SOURCE_LFP_KEY_CARRIER_READING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?b g:V->num#V list#V. c_subset(st_core S)b(bound(source_dropFrame k rho)) /\
     (!z. st_mem S z b ==> source_occAdm q(g z) /\ source_occHolds S(source_dropFrame k rho)(g z)) /\
     (!sigma'. source_dropRel k rel(source_dropFrame k rho)sigma' /\ source_keyValid k rel sigma' /\
       (!z. st_mem S z b ==> source_occHolds S sigma'(g z)) ==>
       st_mem S x(st_app S(source_lfpCarrier S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds sigma')m)
        (source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)us)m)
          (MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)indices))))`
   (X_CHOOSE_THEN `b:V`(X_CHOOSE_THEN `g:V->num#V list#V`(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "keep"))))) THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o SPECL[`source_dropFrame k rho`;
     `source_tupW S(source_lfpIndexLevel D(Level_substFn phi(cv_lparams cv)us)m)(MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)(indices:kexpr list))`;`x:V`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_KEY_VALID_PAIR];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`b:V`;`\z:V. source_liftOccurrence k(g z)`] THEN
  ASM_REWRITE_TAC[SOURCE_OCC_ADM_RAISE;GSYM SOURCE_OCC_HOLDS_DROP] THEN
  X_GEN_TAC `rho':num->V` THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
   `phi:kname->num`;`rho':num->V`;`us:klevel list`;`ds:kexpr list`;`indices:kexpr list`;`hi:num`;`k:num`]SOURCE_LFP_KEY_CARRIER_READING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NESTED_TYPED_ON];STRIP_TAC] THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho)(indices:kexpr list)=
    MAP(\a. interp S cval env(source_readAt(hi+k)a)phi rho')indices` ASSUME_TAC THENL
   [MP_TAC(SPECL[`MAP(source_readAt(hi+k))(indices:kexpr list)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
     `rel:(num->V)->(num->V)->bool`;`rho:num->V`;`rho':num->V`]SOURCE_CONST_MAP_READING) THEN
    ASM_REWRITE_TAC[GSYM MAP_o;o_DEF];ALL_TAC] THEN
  USE_THEN "keep"(MP_TAC o SPEC `source_dropFrame k rho'`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_DROP_REL_PAIR;SOURCE_KEY_VALID_PAIR];ASM_REWRITE_TAC[]]);;
let source_stored_key_access_theorems=[
 "SOURCE_KEY_VALID_PAIR",SOURCE_KEY_VALID_PAIR;
 "SOURCE_LFP_KEY_FIELD_ACCESS",SOURCE_LFP_KEY_FIELD_ACCESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED KEY ACCESS VERIFIED] %s\n%!" name)source_stored_key_access_theorems;;
