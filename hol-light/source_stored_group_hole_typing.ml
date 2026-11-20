(* A typed tuple supplies a value in each exact instantiated group type.
   The Pi codomain is the source sort, so no type-membership inversion or
   extra semantic reading premise is needed. *)
open Con_leche;;
open Set_theory_family;;
open Set_theory_tuple;;
open Source_stored_instance_type;;
open Source_hole_values;;
open Source_field_towers;;
let SOURCE_TUPLE_HOLE_TYPE_MEMBER = prove
 (`!S cval env phi rho w k ids iws X m s.
   SetTheory S /\ m<k /\ Level_eval phi s=w /\
   c_inTupleSpace(st_core S)w k(\j. source_fieldTower S cval env phi rho(iws j)(ids j))X ==>
   st_mem S(source_holeFamily S cval env phi rho(ids m)(\ys. st_app S(X m)(source_tupW S(iws m)ys)))
    (interp S cval env(source_mkPis((ids:num->kexpr list)m)(ESort s))phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM SOURCE_PI_FIELDS_READING] THEN
  MATCH_MP_TAC SOURCE_HOLE_FAMILY_MEMBER THEN ASM_REWRITE_TAC[interp] THEN CONJ_TAC THENL
   [X_GEN_TAC `xs:V list` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[st_mem;st_typeU;st_univ;st_app] THEN MATCH_MP_TAC C_FAMSPACE_APP_TYU THEN
    EXISTS_TAC `source_fieldTower S cval env phi rho((iws:num->num)m)((ids:num->kexpr list)m)` THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[c_inTupleSpace];REWRITE_TAC[GSYM st_mem] THEN ASM_SIMP_TAC[SOURCE_FIELD_TOWER_MEMBERS] THEN
      EXISTS_TAC `xs:V list` THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[ST_ISTY_TYPEU]]);;
let SOURCE_LFP_INSTANCE_HOLE_MEMBER = prove
 (`!S D env cval m n cv caps ctx hi us ds ni ty phi rho X.
   SetTheory S /\ source_lfpFormerEntry D env m n cv caps /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_ctxFind ctx=Env_find env /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   ALL(\a. source_fvarRange a<=hi /\ source_bvarBound a=0)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\ m<source_lfpWidth D /\
   c_inTupleSpace(st_core S)(source_lfpLevel D(Level_substFn phi(cv_lparams cv)us))(source_lfpWidth D)
    (source_lfpIndexSpace S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds rho))X ==>
   st_mem S(source_lfpHole S D(Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds rho)X m)
    (interp S cval env(source_readAt hi ty)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env(source_readAt hi ty)phi rho=
    interp S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
     (source_mkPis(source_lfpIndices D m)(ESort(source_formerSort cv)))
     (Level_substFn phi(cv_lparams cv)us)(source_groupKeyFrame S cval env phi hi ds rho)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_INSTANCE_TYPE_READING THEN MAP_EVERY EXISTS_TAC
     [`n:kname`;`caps:ind_caps`;`ctx:source_nest_ctx`;`ni:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_LFP_HOLE] THEN MATCH_MP_TAC SOURCE_TUPLE_HOLE_TYPE_MEMBER THEN
  MAP_EVERY EXISTS_TAC[`source_lfpLevel D(Level_substFn phi(cv_lparams cv)us)`;`source_lfpWidth D`] THEN
  ASM_REWRITE_TAC[GSYM SOURCE_LFP_INDEX_SPACE] THEN ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY]);;
let source_stored_group_hole_typing_theorems=[
 "SOURCE_TUPLE_HOLE_TYPE_MEMBER",SOURCE_TUPLE_HOLE_TYPE_MEMBER;
 "SOURCE_LFP_INSTANCE_HOLE_MEMBER",SOURCE_LFP_INSTANCE_HOLE_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP HOLE TYPING VERIFIED] %s\n%!" name)source_stored_group_hole_typing_theorems;;
