(* An actually occurring named container must have a parameter.  The
   positivity checker has rejected occurrences in every index argument. *)
open Con_leche;;
open Source_positivity_field_leaf;;
open Source_canonical_return_head;;
open Source_ctor_field_spine;;
open Source_canonical_return_names;;
open Source_positivity_derivation;;
open Source_positivity_tree;;
open Source_positivity_node_structure;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_list_inst;;
open Source_former_parameters;;
let SOURCE_NO_OCC_APP = prove
 (`!args head names lo hi. ~source_nestOcc names lo hi head /\
   ALL(\e. ~source_nestOcc names lo hi e)args ==>
   ~source_nestOcc names lo hi(mkAppN head args)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN;ALL] THEN
  ASM_MESON_TAC[SOURCE_NEST_OCC]);;
let SOURCE_OCCURRING_CONTAINER_POSITIVE = prove
 (`!leaf n us names lo hi np.
   getAppFn leaf=EConst n us /\ ~MEM n names /\ source_nestOcc names lo hi leaf /\
   ALL(\e. ~source_nestOcc names lo hi e)(source_drop np(getAppArgs leaf)) ==>
   0<np`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LT_NZ] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`getAppArgs leaf`;`getAppFn leaf`;`names:kname list`;`lo:num`;`hi:num`]SOURCE_NO_OCC_APP) THEN
  ASM_REWRITE_TAC[MKAPPN_GETAPP;SOURCE_NEST_OCC] THEN
  UNDISCH_TAC `ALL(\e. ~source_nestOcc names lo hi e)(source_drop np(getAppArgs leaf))` THEN
  ASM_REWRITE_TAC[SOURCE_DROP_ZERO]);;
let SOURCE_POS_NAMED_CONTAINER_POSITIVE = prove
 (`!ctx prog leaf roots n us np cs.
   source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   getAppFn leaf=EConst n us /\ source_nestContainer ctx n=SOME(np,cs) ==>
   0<np`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_posFieldLeaf ctx prog leaf roots` THEN
  REWRITE_TAC[SOURCE_POS_FIELD_LEAF] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `i:num`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `h:source_nest_hole` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `nW:kname`(X_CHOOSE_THEN `usW:klevel list`(X_CHOOSE_THEN `npW:num`
    (X_CHOOSE_THEN `csW:(constant_val#num)list`(X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `cty:kexpr`
     (X_CHOOSE_THEN `t:source_pos_tree` STRIP_ASSUME_TAC))))))))) THENL
   [ASM_MESON_TAC[];
    MP_TAC(ASSUME `getAppFn leaf=EFVar i ty`) THEN
    REWRITE_TAC[ASSUME `getAppFn leaf=EConst n us`;distinctness "kexpr"];
    MP_TAC(ASSUME `getAppFn leaf=EConst nW usW`) THEN
    REWRITE_TAC[ASSUME `getAppFn leaf=EConst n us`;injectivity "kexpr"] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    MP_TAC(ASSUME `source_nestContainer ctx nW=SOME(npW,csW)`) THEN
    ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    MATCH_MP_TAC SOURCE_OCCURRING_CONTAINER_POSITIVE THEN
    MAP_EVERY EXISTS_TAC[`leaf:kexpr`;`nW:kname`;`usW:klevel list`;`source_ctxNames ctx`;
     `source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
    ASM_REWRITE_TAC[]]);;
let SOURCE_POS_POSITIVE_CONTAINER_KEY = new_definition
 `source_posPositiveContainerKey ctx t <=> ?cs.
   source_nestContainer ctx(source_keyName(source_posKey t))=
    SOME(LENGTH(source_keyArgs(source_posKey t)),cs) /\
   0<LENGTH(source_keyArgs(source_posKey t))`;;
let SOURCE_POS_DERIV_POSITIVE_CONTAINER_KEYS = prove
 (`!r env ctx judgement roots. source_posDeriv r env ctx judgement roots ==>
   ALL(source_posPositiveContainerKey ctx)(source_posForest roots)`,
  MATCH_MP_TAC SOURCE_POS_DERIV_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_FOREST_APPEND;SOURCE_POS_NODES;APPEND_NIL;ALL;ALL_APPEND;
   SOURCE_POS_POSITIVE_CONTAINER_KEY;SOURCE_POS_KEY;SOURCE_KEYNAME;SOURCE_KEYARGS] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;LE_ADD] THEN EXISTS_TAC `cs:(constant_val#num)list` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_OCCURRING_CONTAINER_POSITIVE THEN
  MAP_EVERY EXISTS_TAC[`w:kexpr`;`n:kname`;`us:klevel list`;`source_ctxNames ctx`;
   `source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
  ASM_REWRITE_TAC[]);;
let source_positivity_container_positive_theorems=[
 "SOURCE_NO_OCC_APP",SOURCE_NO_OCC_APP;
 "SOURCE_OCCURRING_CONTAINER_POSITIVE",SOURCE_OCCURRING_CONTAINER_POSITIVE;
 "SOURCE_POS_NAMED_CONTAINER_POSITIVE",SOURCE_POS_NAMED_CONTAINER_POSITIVE;
 "SOURCE_POS_DERIV_POSITIVE_CONTAINER_KEYS",SOURCE_POS_DERIV_POSITIVE_CONTAINER_KEYS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CONTAINER POSITIVE VERIFIED] %s\n%!" name)source_positivity_container_positive_theorems;;
