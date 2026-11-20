(* The computed crest image frame is the actual stored candidate frame.
   The source may enumerate its mutual group in a different order; its
   first-match name lookup is preserved throughout the reindexing. *)
open Con_leche;;
open Source_stored_group_relation;;
open Source_group_replacement;;
open Source_key_frame_reading;;
open Source_crest_type_reading;;
open Source_ctor_position_metadata;;
open Source_constructor_indices;;
open Source_recorded_row_exact;;
let SOURCE_MAP_IDX_NTH = prove
 (`!f:num->A->B. !xs:A list. !i x. source_nthOption xs i=SOME x ==>
   source_nthOption(source_mapIdx f xs)i=SOME(f i x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<LENGTH(xs:A list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_MAP_IDX;SOURCE_NTH_OPTION_MAP] THEN
  SUBGOAL_THEN `source_nthOption(source_zip(list_of_seq(\j:num. j)(LENGTH(xs:A list)))xs)i=SOME(i,x)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NTH_OPTION_ZIP THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SOURCE_NTH_OPTION;LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ;SOURCE_NTH_OPTION_RUN];
    ASM_REWRITE_TAC[SOURCE_OPTION_MAP;FST;SND]]);;
let SOURCE_ENUMERATED_GROUP_HOLES_SHAPE = prove
 (`!grp:(kname#kexpr)list. !hi.
   LENGTH(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)=LENGTH grp /\
   ALL(\h. source_bvarBound h=0)(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAP_IDX;LENGTH_MAP;ALL_MAP;o_DEF;SOURCE_BVARBOUND] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(grp:(kname#kexpr)list))`;`grp:(kname#kexpr)list`]SOURCE_ZIP_LEFT) THEN
    REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN DISCH_THEN(MP_TAC o AP_TERM `LENGTH:num list->num`) THEN
    REWRITE_TAC[LENGTH_MAP;LENGTH_LIST_OF_SEQ];
    REWRITE_TAC[GSYM ALL_MEM]]);;
let SOURCE_LFP_MEMBER_EXACT = prove
 (`!D n m. source_nameNodup(source_lfpNames D) /\ source_nthOption(source_lfpNames D)m=SOME n ==>
   source_lfpMember D n=m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM n(source_lfpNames D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`n:kname`]SOURCE_LFP_MEMBER_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_findIndex n(source_lfpNames D)=SOME m /\
    source_findIndex n(source_lfpNames D)=SOME(source_lfpMember D n)` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_NTH_FIND_INDEX THEN ASM_REWRITE_TAC[];
    MESON_TAC[injectivity "option"]]);;
let SOURCE_ENUMERATED_GROUP_HOLE_READ = prove
 (`!S D psi params X grp hi rho cval env phi j p.
   source_nthOption grp j=SOME p ==>
   interp S cval env(source_readAt(hi+LENGTH grp)
    (source_getDefault(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)j(EBVar 0)))phi
    (source_consValues(source_lfpGroupValues S D psi params X grp)rho)=
   source_lfpHole S D psi params X(source_lfpMember D(FST p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_getDefault(source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp)j(EBVar 0)=
    EFVar(hi+j)(SND(p:kname#kexpr))` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_GET_DEFAULT_NTH THEN
    MP_TAC(ISPECL[`\i p:kname#kexpr. EFVar(hi+i)(SND p)`;`grp:(kname#kexpr)list`;`j:num`;`p:kname#kexpr`]SOURCE_MAP_IDX_NTH) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES;SOURCE_BLOCK_HOLE_INDEX;
     SOURCE_LFP_GROUP_VALUE_AT]]);;
let SOURCE_REORDERED_GROUP_HOLES_READ = prove
 (`!S D psi params X grp hi rho cval env phi names.
   (!c. MEM c names ==> MEM c(MAP FST grp)) ==>
   MAP(\h. interp S cval env(source_readAt(hi+LENGTH grp)h)phi
    (source_consValues(source_lfpGroupValues S D psi params X grp)rho))
    (source_reorderedHoles names(MAP FST grp)(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp))=
   MAP(\c. source_lfpHole S D psi params X(source_lfpMember D c))names`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_REORDERED_HOLES;GSYM MAP_o;o_DEF] THEN
  MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `c:kname` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?j. source_findIndex c(MAP FST(grp:(kname#kexpr)list))=SOME j`
    (X_CHOOSE_THEN `j:num` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_FIND_INDEX_PRESENT];ALL_TAC] THEN
  SUBGOAL_THEN `j<LENGTH(grp:(kname#kexpr)list) /\ FST(EL j grp)=c` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`MAP FST(grp:(kname#kexpr)list)`;`c:kname`;`j:num`]SOURCE_FIND_INDEX_NTH) THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN;LENGTH_MAP] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[EL_MAP] THEN ASM_MESON_TAC[EL_MAP];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`psi:kname->num`;`params:num->V`;`X:num->V`;
    `grp:(kname#kexpr)list`;`hi:num`;`rho:num->V`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`j:num`;`EL j(grp:(kname#kexpr)list)`]SOURCE_ENUMERATED_GROUP_HOLE_READ) THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN]);;
let SOURCE_MEMBER_HOLES_NAMES = prove
 (`!S D psi params X. source_nameNodup(source_lfpNames D) ==>
   MAP(\c. source_lfpHole S D psi params X(source_lfpMember D c))(source_lfpNames D)=
   source_memberHoles S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)psi params
    (source_lfpMembers D)(source_lfpIndices D)(source_lfpIndexLevel D psi)X`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LIST_EQ;LENGTH_MAP;SOURCE_MEMBER_HOLES_LENGTH;SOURCE_LFP_MEMBERS] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EL_MAP;SOURCE_MEMBER_HOLES;SOURCE_LFP_MEMBERS;EL_LIST_OF_SEQ] THEN
  SUBGOAL_THEN `source_lfpMember D(EL i(source_lfpNames D))=i` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_MEMBER_EXACT THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN];
    REWRITE_TAC[SOURCE_LFP_HOLE]]);;
let SOURCE_GROUP_KEY_IMAGE_FRAME = prove
 (`!S D psi X grp hi rho cval env phi ds.
   source_nameNodup(source_lfpNames D) /\
   (!c. MEM c(source_lfpNames D) ==> MEM c(MAP FST grp)) /\
   ALL(\e. source_fvarRange e<=hi /\ source_bvarBound e=0)ds ==>
   source_keyImageFrame S cval env phi(hi+LENGTH grp)
    (source_consValues(source_lfpGroupValues S D psi(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho)
    (APPEND ds(source_reorderedHoles(source_lfpNames D)(MAP FST grp)
     (source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)))(source_dropFrame hi rho)=
   source_lfpFrame S D psi(source_groupKeyFrame S cval env phi hi ds rho)X`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_KEY_IMAGE_FRAME;MAP_APPEND;SOURCE_CONS_VALUES_APPEND] THEN
  ASM_SIMP_TAC[SOURCE_REORDERED_GROUP_HOLES_READ;SOURCE_MEMBER_HOLES_NAMES] THEN
  SUBGOAL_THEN `MAP(\h. interp S cval env(source_readAt(hi+LENGTH grp)h)phi
    (source_consValues(source_lfpGroupValues S D psi(source_groupKeyFrame S cval env phi hi ds rho)X grp)rho))ds=
   MAP(\h. interp S cval env(source_readAt hi h)phi rho)ds` SUBST1_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    MP_TAC(SPECL[`hi:num`;`e:kexpr`;
      `source_lfpGroupValues S D psi(source_groupKeyFrame S cval env phi hi ds rho)X grp`;
      `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_SCOPED_HOLE_LIFT_READ) THEN
    REWRITE_TAC[SOURCE_LFP_GROUP_VALUES_LENGTH] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];MESON_TAC[]];
    REWRITE_TAC[SOURCE_LFP_FRAME;SOURCE_GROUP_KEY_FRAME]]);;
let source_group_image_frame_theorems=[
 "SOURCE_MAP_IDX_NTH",SOURCE_MAP_IDX_NTH;
 "SOURCE_ENUMERATED_GROUP_HOLES_SHAPE",SOURCE_ENUMERATED_GROUP_HOLES_SHAPE;
 "SOURCE_LFP_MEMBER_EXACT",SOURCE_LFP_MEMBER_EXACT;
 "SOURCE_ENUMERATED_GROUP_HOLE_READ",SOURCE_ENUMERATED_GROUP_HOLE_READ;
 "SOURCE_REORDERED_GROUP_HOLES_READ",SOURCE_REORDERED_GROUP_HOLES_READ;
 "SOURCE_MEMBER_HOLES_NAMES",SOURCE_MEMBER_HOLES_NAMES;
 "SOURCE_GROUP_KEY_IMAGE_FRAME",SOURCE_GROUP_KEY_IMAGE_FRAME];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP IMAGE FRAME VERIFIED] %s\n%!" name)source_group_image_frame_theorems;;
