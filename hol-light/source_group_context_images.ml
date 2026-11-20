(* The executed ordered member group supplies every original parameter
   image and generated hole in the actual extended semantic context. *)
open Con_leche;;
open Source_prefix_hole_context;;
open Source_iota_context_extension;;
open Source_container_hole_frames;;
let SOURCE_ALL2_LEFT_PREDICATE = prove
 (`!xs:A list. !ys:B list. !R P. ALL2 R xs ys /\ (!x y. R x y ==> P x) ==> ALL P xs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  REWRITE_TAC[ALL2;ALL] THEN ASM_MESON_TAC[]);;
let SOURCE_GROUP_CONTEXT_IMAGES = prove
 (`!grp:(kname#kexpr)list. !ds values S cval env phi d Gamma rho.
   LENGTH values=LENGTH grp /\ ALL(source_iotaGood S cval env phi d Gamma rho)ds /\
   ALL(\p. source_iotaGood S cval env phi d Gamma rho(SND p))grp /\
   ALL(\p. source_gradedTy S cval env phi rho(source_readAt d(SND p)))grp ==>
   ALL(source_iotaGood S cval env phi(d+LENGTH grp)
    (APPEND(REVERSE(source_readFields d(MAP SND grp)))Gamma)(source_consValues values rho))
    (APPEND ds(source_mapIdx(\i p. EFVar(d+i)(SND p))grp))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ALL(source_iotaGood S cval env phi d Gamma rho)ds` THEN MATCH_MP_TAC MONO_ALL THEN
    X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    MP_TAC(SPECL[`source_readFields d(MAP SND(grp:(kname#kexpr)list))`;`values:V list`;`S:st_ops`;
      `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`e:kexpr`]
      SOURCE_IOTA_GOOD_PREFIX) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_MAP_IDX;ALL_MAP;o_DEF] THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `q:num#kname#kexpr` THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`grp:(kname#kexpr)list`;`FST(q:num#kname#kexpr)`;`SND(q:num#kname#kexpr)`;
    `(NAnon,ESort LZero)`]SOURCE_ENUMERATED_MEMBER) THEN ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN
  SUBGOAL_THEN `EL(FST(q:num#kname#kexpr))grp=SND q` ASSUME_TAC THENL
   [UNDISCH_TAC `source_getDefault(grp:(kname#kexpr)list)(FST(q:num#kname#kexpr))(NAnon,ESort LZero)=SND q` THEN
    ASM_REWRITE_TAC[SOURCE_GET_DEFAULT];ALL_TAC] THEN
  MP_TAC(SPECL[`MAP SND(grp:(kname#kexpr)list)`;`values:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`d:num`;`Gamma:kexpr list`;`rho:num->V`;`FST(q:num#kname#kexpr)`;
    `SND(SND(q:num#kname#kexpr))`]SOURCE_PREFIX_ANNOTATED_IOTA) THEN
  ASM_REWRITE_TAC[LENGTH_MAP;ALL_MAP;o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SOURCE_NTH_OPTION;LENGTH_MAP;EL_MAP]);;
let source_group_context_images_theorems=[
 "SOURCE_ALL2_LEFT_PREDICATE",SOURCE_ALL2_LEFT_PREDICATE;
 "SOURCE_GROUP_CONTEXT_IMAGES",SOURCE_GROUP_CONTEXT_IMAGES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP CONTEXT IMAGES VERIFIED] %s\n%!" name)source_group_context_images_theorems;;
