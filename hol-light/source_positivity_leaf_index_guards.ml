(* Index-expression independence is recovered from the executed leaf
   checks, with the actual container query fixing the named suffix. *)
open Con_leche;;
open Source_positivity_field_leaf;;
let SOURCE_POS_NAMED_LEAF_INDEX_GUARDS = prove
 (`!ctx prog leaf ts name levels np cs.
   source_posFieldLeaf ctx prog leaf ts /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   getAppFn leaf=EConst name levels /\ source_nestContainer ctx name=SOME(np,cs) ==>
   ~MEM name(source_ctxNames ctx) /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)
    (source_drop np(getAppArgs leaf))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_posFieldLeaf ctx prog leaf ts` THEN
  ASM_REWRITE_TAC[SOURCE_POS_FIELD_LEAF;distinctness "kexpr";injectivity "kexpr"] THEN
  DISCH_THEN(X_CHOOSE_THEN `name':kname`(X_CHOOSE_THEN `levels':klevel list`
   (X_CHOOSE_THEN `np':num`(X_CHOOSE_THEN `cs':(constant_val#num)list`(X_CHOOSE_THEN `ni:num`
    (X_CHOOSE_THEN `cty:kexpr`(X_CHOOSE_THEN `u:source_pos_tree` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `(np:num)=np'` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nestContainer ctx name'=SOME(np',cs')`) THEN
    REWRITE_TAC[GSYM(ASSUME `(name:kname)=name'`);
     ASSUME `source_nestContainer ctx name=SOME(np,cs)`;injectivity "option";PAIR_EQ] THEN SIMP_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_POS_HOLE_LEAF_INDEX_GUARDS = prove
 (`!ctx prog leaf ts slot ty.
   source_posFieldLeaf ctx prog leaf ts /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   getAppFn leaf=EFVar slot ty ==>
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs leaf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_posFieldLeaf ctx prog leaf ts` THEN
  ASM_REWRITE_TAC[SOURCE_POS_FIELD_LEAF;distinctness "kexpr";injectivity "kexpr"] THEN MESON_TAC[]);;
let source_positivity_leaf_index_guards_theorems=[
 "SOURCE_POS_NAMED_LEAF_INDEX_GUARDS",SOURCE_POS_NAMED_LEAF_INDEX_GUARDS;
 "SOURCE_POS_HOLE_LEAF_INDEX_GUARDS",SOURCE_POS_HOLE_LEAF_INDEX_GUARDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY LEAF INDEX GUARDS VERIFIED] %s\n%!" name)source_positivity_leaf_index_guards_theorems;;
