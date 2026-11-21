(* Every node in the extracted forest has its own checked frame and a
   precise occurrence/ancestor stack. Cache reuse explicitly resets the
   frame stack, retaining parameters below all frame holes. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_positivity_derivation;;
open Source_positivity_node_structure;;
let SOURCE_POS_DERIV_STRONG_INDUCT = derive_strong_induction(SOURCE_POS_DERIV_RULES,SOURCE_POS_DERIV_INDUCT);;
let SOURCE_POS_HEAD_MEMBER = prove
 (`!grp:(kname#kexpr)list. !n ty. source_nthOption grp 0=SOME(n,ty) ==> MEM n(MAP FST grp)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN STRIP_TAC THEN
  REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `(n:kname,ty:kexpr)` THEN
  ASM_MESON_TAC[MEM_EL;FST]);;
let SOURCE_POS_NODE_FRAME = new_definition
 `source_posNodeFrame r env ctx t <=>
   source_posDeriv r env ctx(SourcePosFrame(source_posAnc t)(source_keyLevels(source_posKey t))
    (source_keyArgs(source_posKey t))(source_posGroup t))(source_posKids t) /\
   MEM(source_keyName(source_posKey t))(MAP FST(source_posGroup t)) /\
   ALL(\k. source_posOcc k=source_posGroupStack ctx(source_posAnc t)(source_keyLevels(source_posKey t))
     (source_keyArgs(source_posKey t))(source_posGroup t))(source_posKids t) /\
   ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx(LENGTH(source_posAnc t)))(source_keyArgs(source_posKey t)) /\
   ((source_posAnc t=source_posOcc t /\ ?ty. source_nthOption(source_posGroup t)0=SOME(source_keyName(source_posKey t),ty)) \/
    (source_posAnc t=[] /\ ALL(\x. source_fvarRange x<=source_hiAt ctx 0)(source_keyArgs(source_posKey t))))`;;
let SOURCE_POS_DERIV_NODE_FRAMES = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==>
   ALL(source_posNodeFrame r env ctx)(source_posForest ts)`,
  MATCH_MP_TAC SOURCE_POS_DERIV_STRONG_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_FOREST_APPEND;SOURCE_POS_NODES;APPEND_NIL;ALL;ALL_APPEND] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_POS_NODE_FRAME;SOURCE_POS_OCC;SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP;SOURCE_POS_KIDS;
    SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS;LENGTH] THEN
  ASM_MESON_TAC[SOURCE_POS_DERIV_TOP;SOURCE_POS_J_OCC;SOURCE_POS_HEAD_MEMBER;GSYM ALL_MEM]);;
let source_positivity_node_frames_theorems=[
 "SOURCE_POS_DERIV_STRONG_INDUCT",SOURCE_POS_DERIV_STRONG_INDUCT;
 "SOURCE_POS_HEAD_MEMBER",SOURCE_POS_HEAD_MEMBER;
 "SOURCE_POS_DERIV_NODE_FRAMES",SOURCE_POS_DERIV_NODE_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE FRAMES VERIFIED] %s\n%!" name)source_positivity_node_frames_theorems;;
