(* Accessibility compares arbitrary tuples at the two actual key frames.
   It does not impose a tuple order.  Symmetry, left reflexivity, ordinary
   variable agreement and full-arity point freedom are derived from the
   enclosing relation and the concrete stored hole assignments. *)
open Con_leche;;
open Source_recursive_frame_shift;;
open Source_stored_group_values;;
let SOURCE_GROUP_KEY_FRAME = new_definition
 `source_groupKeyFrame S cval env phi hi ds rho =
   source_consValues(MAP(\e. interp S cval env(source_readAt hi e)phi rho)ds)(source_dropFrame hi rho)`;;
let SOURCE_LFP_GROUP_REL = new_definition
 `source_lfpGroupRel S D psi grp key rel sigma sigma' <=>
   ?rho rho' X Y. rel rho rho' /\
    c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi(key rho))X /\
    c_inTupleSpace(st_core S)(source_lfpLevel D psi)(source_lfpWidth D)(source_lfpIndexSpace S D psi(key rho'))Y /\
    sigma=source_consValues(source_lfpGroupValues S D psi(key rho)X grp)rho /\
    sigma'=source_consValues(source_lfpGroupValues S D psi(key rho')Y grp)rho'`;;
let SOURCE_LFP_GROUP_OCCURRENCE = new_definition
 `source_lfpGroupOccurrence D (grp:(kname#kexpr)list) q i arity <=>
   (?j p. source_nthOption grp j=SOME p /\ i=LENGTH grp-1-j /\
     arity=LENGTH(source_lfpIndices D(source_lfpMember D(FST p)))) \/
   (LENGTH grp<=i /\ q(i-LENGTH grp)arity)`;;
let SOURCE_GROUP_MASK = new_definition
 `source_groupMask n mask i <=> i<n \/ mask(i-n)`;;
let SOURCE_LFP_GROUP_REL_SYMM = prove
 (`!S D psi grp key rel. (!rho rho'. rel rho rho' ==> rel rho' rho) ==>
   !sigma sigma'. source_lfpGroupRel S D psi grp key rel sigma sigma' ==>
    source_lfpGroupRel S D psi grp key rel sigma' sigma`,
  REWRITE_TAC[SOURCE_LFP_GROUP_REL] THEN MESON_TAC[]);;
let SOURCE_LFP_GROUP_REL_LEFT_REFL = prove
 (`!S D psi grp key rel. (!rho rho'. rel rho rho' ==> rel rho rho) ==>
   !sigma sigma'. source_lfpGroupRel S D psi grp key rel sigma sigma' ==>
    source_lfpGroupRel S D psi grp key rel sigma sigma`,
  REWRITE_TAC[SOURCE_LFP_GROUP_REL] THEN MESON_TAC[]);;
let SOURCE_LFP_GROUP_REL_AGREE = prove
 (`!S D psi grp key rel mask. source_agreesOff rel mask ==>
   source_agreesOff(source_lfpGroupRel S D psi grp key rel)(source_groupMask(LENGTH grp)mask)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_AGREES_OFF;SOURCE_AGREE_OFF;SOURCE_LFP_GROUP_REL] THEN
  DISCH_THEN(LABEL_TAC "outer") THEN MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V`
    (X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)))) THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[SOURCE_GROUP_MASK;DE_MORGAN_THM;NOT_LT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_LFP_GROUP_VALUES_OUTER] THEN
  USE_THEN "outer"(fun th->MP_TAC(SPEC `i-LENGTH(grp:(kname#kexpr)list)`(MATCH_MP(SPECL[`rho:num->V`;`rho':num->V`]th)(ASSUME `(rel:(num->V)->(num->V)->bool)rho rho'`)))) THEN ASM_REWRITE_TAC[]);;
let SOURCE_LFP_GROUP_REL_POINT_FREE = prove
 (`!S D psi grp key rel q. SetTheory S /\ ~(source_lfpLevel D psi=0) /\
   source_lfpWidth D=source_lfpMembers D /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   source_occPtFree S q rel ==>
   source_occPtFree S(source_lfpGroupOccurrence D grp q)(source_lfpGroupRel S D psi grp key rel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_OCC_PT_FREE;SOURCE_LFP_GROUP_REL] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma0:num->V`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho0:num->V`
    (X_CHOOSE_THEN `X:num->V`(X_CHOOSE_THEN `Y:num->V` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`vs:V list`] THEN REWRITE_TAC[SOURCE_LFP_GROUP_OCCURRENCE] THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `p:kname#kexpr` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LFP_GROUP_POINT_FREE THEN
    EXISTS_TAC `p:kname#kexpr` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SOURCE_LFP_GROUP_VALUES_OUTER] THEN
    ASM_MESON_TAC[SOURCE_OCC_PT_FREE]]);;
let source_stored_group_relation_theorems=[
 "SOURCE_LFP_GROUP_REL_SYMM",SOURCE_LFP_GROUP_REL_SYMM;
 "SOURCE_LFP_GROUP_REL_LEFT_REFL",SOURCE_LFP_GROUP_REL_LEFT_REFL;
 "SOURCE_LFP_GROUP_REL_AGREE",SOURCE_LFP_GROUP_REL_AGREE;
 "SOURCE_LFP_GROUP_REL_POINT_FREE",SOURCE_LFP_GROUP_REL_POINT_FREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP RELATION VERIFIED] %s\n%!" name)source_stored_group_relation_theorems;;
