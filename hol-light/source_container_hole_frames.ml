(* The source's enumerated mutual-container holes carry the actual stored
   type annotations and fit the extended positivity frame. *)
open Con_leche;;
open Source_minor_selection;;
open Source_crest_image_frames;;
open Source_container_type_frames;;
let SOURCE_MAP_IDX_LENGTH = prove
 (`!f:num->A->B. !xs:A list. LENGTH(source_mapIdx f xs)=LENGTH xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAP_IDX;LENGTH_MAP] THEN
  MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(xs:A list))`;`xs:A list`]SOURCE_ZIP_LEFT) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN DISCH_THEN(MP_TAC o AP_TERM `LENGTH:num list->num`) THEN
  REWRITE_TAC[LENGTH_MAP;LENGTH_LIST_OF_SEQ]);;
let SOURCE_NEST_ENUMERATED_HOLE_FRAME = prove
 (`!grp:(kname#kexpr)list. !hi i p. ALL(\q. source_frame hi(SND q))grp /\
   MEM(i,p)(source_zip(list_of_seq(\j:num. j)(LENGTH grp))grp) ==>
   source_frame(hi+LENGTH grp)(EFVar(hi+i)(SND p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`grp:(kname#kexpr)list`;`i:num`;`p:kname#kexpr`;`(NAnon,ESort LZero)`]SOURCE_ENUMERATED_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame hi(SND(p:kname#kexpr))` ASSUME_TAC THENL
   [SUBGOAL_THEN `MEM(p:kname#kexpr)grp` ASSUME_TAC THENL
     [UNDISCH_TAC `source_getDefault(grp:(kname#kexpr)list)i(NAnon,ESort LZero)=p` THEN
      ASM_REWRITE_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL];
      ASM_MESON_TAC[ALL_MEM]];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_WF_FVAR_FRAME THEN ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
  MATCH_MP_TAC SOURCE_FRAME_MONO THEN EXISTS_TAC `hi:num` THEN ASM_REWRITE_TAC[LE_ADD]);;
let SOURCE_NEST_FRAME_HOLES_FRAMED = prove
 (`!grp:(kname#kexpr)list. !hi. ALL(\p. source_frame hi(SND p))grp ==>
   ALL(source_frame(hi+LENGTH grp))(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_MAP_IDX;ALL_MAP;o_DEF] THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `q:num#kname#kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_NEST_ENUMERATED_HOLE_FRAME THEN ASM_REWRITE_TAC[PAIR]);;
let SOURCE_NEST_FRAME_CREST_FRAMED = prove
 (`!grp:(kname#kexpr)list. !hi ds us cty crest. ALL(source_frame hi)ds /\ ALL(\p. source_frame hi(SND p))grp /\
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_nestCrest(MAP FST grp)us ds(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cty=SOME crest ==>
   source_frame(hi+LENGTH grp)crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CREST_FRAMED_IMAGES THEN
  MAP_EVERY EXISTS_TAC[`MAP FST(grp:(kname#kexpr)list)`;`us:klevel list`;`ds:kexpr list`;
    `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;`cty:kexpr`] THEN
  ASM_REWRITE_TAC[LENGTH_MAP;SOURCE_MAP_IDX_LENGTH;LE_0;ALL_APPEND] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ALL(source_frame hi)ds` THEN MATCH_MP_TAC MONO_ALL THEN
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_FRAME_MONO THEN EXISTS_TAC `hi:num` THEN ASM_REWRITE_TAC[LE_ADD];
    MATCH_MP_TAC SOURCE_NEST_FRAME_HOLES_FRAMED THEN ASM_REWRITE_TAC[]]);;
let source_container_hole_frames_theorems=[
 "SOURCE_MAP_IDX_LENGTH",SOURCE_MAP_IDX_LENGTH;
 "SOURCE_NEST_ENUMERATED_HOLE_FRAME",SOURCE_NEST_ENUMERATED_HOLE_FRAME;
 "SOURCE_NEST_FRAME_HOLES_FRAMED",SOURCE_NEST_FRAME_HOLES_FRAMED;
 "SOURCE_NEST_FRAME_CREST_FRAMED",SOURCE_NEST_FRAME_CREST_FRAMED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONTAINER HOLE FRAMES VERIFIED] %s\n%!" name)source_container_hole_frames_theorems;;
