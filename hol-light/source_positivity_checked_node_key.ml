(* Frame inversion retains the actual inferred group head. Every group's
   checked instance supplies the same key arguments at the ancestor depth. *)
open Con_leche;;
open Source_positivity_frame_origin;;
open Source_positivity_node_frames;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_tree;;
let SOURCE_POS_GROUP_NONEMPTY = prove
 (`!grp:(kname#kexpr)list. !n. MEM n(MAP FST grp) ==> 0<LENGTH grp`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;MEM;LENGTH;LT_0]);;
let SOURCE_POS_NODE_CHECKED_KEY = prove
 (`!r env ctx t. source_posNodeFrame r env ctx t /\ source_posInstNode ctx t ==>
   ?n ni ty out. MEM n(MAP FST(source_posGroup t)) /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH(source_posAnc t)))
     (SourceNestKey n(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t)))=INR(ni,ty) /\
    source_call_infer r env(source_hiAt ctx(LENGTH(source_posAnc t)))
     (mkAppN(EConst n(source_keyLevels(source_posKey t)))(source_keyArgs(source_posKey t)))=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_posDeriv r env ctx(SourcePosFrame(source_posAnc t)(source_keyLevels(source_posKey t))
    (source_keyArgs(source_posKey t))(source_posGroup t))(source_posKids t) /\
    MEM(source_keyName(source_posKey t))(MAP FST(source_posGroup t)) /\
    source_posGroupInstances ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_POS_NODE_FRAME;SOURCE_POS_INST_NODE];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`source_posAnc t`;
   `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`source_posGroup t`;`source_posKids t`]
    SOURCE_POS_FRAME_ORIGIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `cty:kexpr`(X_CHOOSE_THEN `cs:(constant_val#num)list`
    (X_CHOOSE_THEN `out:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `0<LENGTH(source_posGroup t)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_GROUP_NONEMPTY THEN EXISTS_TAC `source_keyName(source_posKey t)` THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_getDefault(source_posGroup t)0(NAnon,ESort LZero))(source_posGroup t)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_GET_DEFAULT;MEM_EL];ALL_TAC] THEN
  UNDISCH_TAC `source_posGroupInstances ctx(source_posAnc t)(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))(source_posGroup t)` THEN
  REWRITE_TAC[SOURCE_POS_GROUP_INSTANCES] THEN DISCH_THEN(MP_TAC o SPEC `source_getDefault(source_posGroup t)0(NAnon,ESort LZero)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `ni:num`) THEN
  MAP_EVERY EXISTS_TAC[`FST(source_getDefault(source_posGroup t)0(NAnon,ESort LZero))`;`ni:num`;
    `SND(source_getDefault(source_posGroup t)0(NAnon,ESort LZero))`;`out:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[MEM_MAP] THEN
  EXISTS_TAC `source_getDefault(source_posGroup t)0(NAnon,ESort LZero)` THEN ASM_REWRITE_TAC[]);;
let source_positivity_checked_node_key_theorems=[
 "SOURCE_POS_GROUP_NONEMPTY",SOURCE_POS_GROUP_NONEMPTY;
 "SOURCE_POS_NODE_CHECKED_KEY",SOURCE_POS_NODE_CHECKED_KEY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CHECKED NODE KEY VERIFIED] %s\n%!" name)source_positivity_checked_node_key_theorems;;
