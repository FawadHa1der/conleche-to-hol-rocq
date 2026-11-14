(* The actual group is evaluated in its source order.  Each member keeps
   its complete frozen index telescope and curried argument list, including
   the off-domain empty/point cases of the source hole family. *)
open Con_leche;;
open Source_prefix_values;;
open Source_recursive_candidate_relation;;
open Source_stored_group_selection;;
let SOURCE_LFP_HOLE = new_definition
 `source_lfpHole S D phi params X m =
   source_holeFamily S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params
    (source_lfpIndices D m)(\vs. st_app S(X m)(source_tupW S(source_lfpIndexLevel D phi m)vs))`;;
let SOURCE_LFP_GROUP_VALUES = new_definition
 `source_lfpGroupValues S D phi params X grp =
   MAP(\p:kname#kexpr. source_lfpHole S D phi params X(source_lfpMember D(FST p)))grp`;;
let SOURCE_LFP_GROUP_VALUES_LENGTH = prove
 (`!S D phi params X grp. LENGTH(source_lfpGroupValues S D phi params X grp)=LENGTH grp`,
  REWRITE_TAC[SOURCE_LFP_GROUP_VALUES;LENGTH_MAP]);;
let SOURCE_LFP_GROUP_VALUE_AT = prove
 (`!S D phi params X grp rho j p. source_nthOption grp j=SOME p ==>
   source_consValues(source_lfpGroupValues S D phi params X grp)rho(LENGTH grp-1-j)=
    source_lfpHole S D phi params X(source_lfpMember D(FST p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LFP_GROUP_VALUES] THEN
  MP_TAC(SPECL[`MAP(\p:kname#kexpr. source_lfpHole S D phi params X(source_lfpMember D(FST p)))grp`;
    `rho:num->V`;`j:num`]SOURCE_CONS_VALUES_INDEX) THEN
  ASM_SIMP_TAC[LENGTH_MAP;EL_MAP]);;
let SOURCE_LFP_GROUP_VALUES_OUTER = prove
 (`!S D phi params X grp rho i. LENGTH grp<=i ==>
   source_consValues(source_lfpGroupValues S D phi params X grp)rho i=rho(i-LENGTH grp)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_lfpGroupValues S D phi params X grp`;`rho:num->V`;`i-LENGTH(grp:(kname#kexpr)list)`]
    SOURCE_CONS_VALUES_OUTER) THEN REWRITE_TAC[SOURCE_LFP_GROUP_VALUES_LENGTH] THEN
  SUBGOAL_THEN `LENGTH(grp:(kname#kexpr)list)+(i-LENGTH grp)=i` SUBST1_TAC THENL
   [ASM_MESON_TAC[SUB_ADD;ADD_SYM];MESON_TAC[]]);;
let SOURCE_LFP_HOLE_FULL = prove
 (`!S D phi params X m vs. SetTheory S /\ LENGTH vs=LENGTH(source_lfpIndices D m) ==>
   (source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params(source_lfpIndices D m)vs /\
    spine_apps S(source_lfpHole S D phi params X m)vs=
      st_app S(X m)(source_tupW S(source_lfpIndexLevel D phi m)vs)) \/
   (~source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params(source_lfpIndices D m)vs /\
    (spine_apps S(source_lfpHole S D phi params X m)vs=st_empty S \/
     spine_apps S(source_lfpHole S D phi params X m)vs=st_pt S))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_HOLE] THEN
  MESON_TAC[SOURCE_HOLE_FULL]);;
let SOURCE_LFP_HOLE_POINT_FREE = prove
 (`!S D phi params X m vs. SetTheory S /\ ~(source_lfpLevel D phi=0) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X /\
   m<source_lfpWidth D /\ LENGTH vs=LENGTH(source_lfpIndices D m) ==>
   ~st_mem S(st_pt S)(spine_apps S(source_lfpHole S D phi params X m)vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_LFP_HOLE] THEN
  MATCH_MP_TAC SOURCE_CANDIDATE_HOLE_POINT_FREE THEN
  MAP_EVERY EXISTS_TAC[`source_lfpLevel D phi`;`source_lfpWidth D`;`source_lfpIndexSpace S D phi params`] THEN
  ASM_REWRITE_TAC[SOURCE_LFP_INDEX_SPACE]);;
let SOURCE_LFP_GROUP_POINT_FREE = prove
 (`!S D phi params X grp rho j p vs. SetTheory S /\ ~(source_lfpLevel D phi=0) /\
   c_inTupleSpace(st_core S)(source_lfpLevel D phi)(source_lfpWidth D)(source_lfpIndexSpace S D phi params)X /\
   source_lfpWidth D=source_lfpMembers D /\
   (!name. MEM name(MAP FST grp) ==> MEM name(source_lfpNames D)) /\
   source_nthOption grp j=SOME p /\ LENGTH vs=LENGTH(source_lfpIndices D(source_lfpMember D(FST p))) ==>
   ~st_mem S(st_pt S)(spine_apps S
     (source_consValues(source_lfpGroupValues S D phi params X grp)rho(LENGTH grp-1-j))vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_LFP_GROUP_VALUE_AT] THEN
  MATCH_MP_TAC SOURCE_LFP_HOLE_POINT_FREE THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `MEM(FST(p:kname#kexpr))(MAP FST(grp:(kname#kexpr)list))` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `p:kname#kexpr` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];
    ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED]]);;
let source_stored_group_values_theorems=[
 "SOURCE_LFP_GROUP_VALUES_LENGTH",SOURCE_LFP_GROUP_VALUES_LENGTH;
 "SOURCE_LFP_GROUP_VALUE_AT",SOURCE_LFP_GROUP_VALUE_AT;
 "SOURCE_LFP_GROUP_VALUES_OUTER",SOURCE_LFP_GROUP_VALUES_OUTER;
 "SOURCE_LFP_HOLE_FULL",SOURCE_LFP_HOLE_FULL;
 "SOURCE_LFP_HOLE_POINT_FREE",SOURCE_LFP_HOLE_POINT_FREE;
 "SOURCE_LFP_GROUP_POINT_FREE",SOURCE_LFP_GROUP_POINT_FREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED GROUP VALUES VERIFIED] %s\n%!" name)source_stored_group_values_theorems;;
