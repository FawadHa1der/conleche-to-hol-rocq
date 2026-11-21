(* The checked node retains the same instantiated seed used by the
   actual group-growth call, including cached group traversals. *)
open Con_leche;;
open Source_positivity_frame_origin;;
open Source_positivity_node_frames;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_group_prefix;;
let SOURCE_POS_NODE_GROUP_RUN = prove
 (`!r env ctx t. source_posNodeFrame r env ctx t /\ source_posInstNode ctx t ==>
   ?n ni ty. MEM n(MAP FST(source_posGroup t)) /\
    source_nestInstType ctx(source_hiAt ctx(LENGTH(source_posAnc t)))
     (SourceNestKey n(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t)))=INR(ni,ty) /\
    source_nestGrowGroup ctx(source_hiAt ctx(LENGTH(source_posAnc t)))
     (source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t))
     (source_nestFrameMates ctx n)[(n,ty)]=INR(source_posGroup t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`source_posAnc t`;
   `source_keyLevels(source_posKey t)`;`source_keyArgs(source_posKey t)`;`source_posGroup t`;`source_posKids t`]
    SOURCE_POS_FRAME_ORIGIN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_POS_NODE_FRAME];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `cs:(constant_val#num)list`
    (X_CHOOSE_THEN `out:kexpr` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_nthOption(source_posGroup t)0=SOME(n,ty) /\ MEM n(MAP FST(source_posGroup t))`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_POS_GROUP_HEAD];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(n:kname,ty:kexpr)(source_posGroup t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `?ni. source_nestInstType ctx(source_hiAt ctx(LENGTH(source_posAnc t)))
    (SourceNestKey n(source_keyLevels(source_posKey t))(source_keyArgs(source_posKey t)))=INR(ni,ty)`
   (X_CHOOSE_TAC `ni:num`) THENL
   [UNDISCH_TAC `source_posInstNode ctx t` THEN
    REWRITE_TAC[SOURCE_POS_INST_NODE;SOURCE_POS_GROUP_INSTANCES] THEN
    DISCH_THEN(MP_TAC o SPEC `(n:kname,ty:kexpr)`) THEN ASM_REWRITE_TAC[FST;SND];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`n:kname`;`ni:num`;`ty:kexpr`] THEN ASM_REWRITE_TAC[]);;
let source_positivity_node_group_run_theorems=["SOURCE_POS_NODE_GROUP_RUN",SOURCE_POS_NODE_GROUP_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY NODE GROUP RUN VERIFIED] %s\n%!" name)source_positivity_node_group_run_theorems;;
