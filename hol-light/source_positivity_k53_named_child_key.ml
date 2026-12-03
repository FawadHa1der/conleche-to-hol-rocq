(* Actual K.53 success transfers to the selected named child's own key,
   including the checked cache path that resets its ancestor stack. *)
open Con_leche;;
open Source_positivity_k53_class_match;;
open Source_positivity_child_key_comparison;;
let SOURCE_POS_K53_NAMED_CHILD_KEY = prove
 (`!r env p tys major ctx prog d nf leafDepth leaf roots f dt field tele majDom walked ys result normalEnv child name levels.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   source_hiAt ctx(LENGTH prog)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\
   source_posNodeFrame r normalEnv ctx child /\ source_posOcc child=prog /\
   source_posKey child=SourceNestKey name levels(source_take(LENGTH(source_majorArgs major))(getAppArgs leaf)) /\
   getAppFn leaf=EConst name levels ==>
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    (source_keyLevels(source_posKey child))
    (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc child)))(source_keyArgs(source_posKey child)))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
    `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
    `roots:source_pos_tree list`;`f:num->kexpr option`;`dt:num`;`field:kexpr`;`tele:kexpr list`;`majDom:kexpr`;
    `walked:kexpr`;`ys:kexpr list`;`result:kexpr`]SOURCE_POS_K53_CLASS_MATCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(CONJUNCTS_THEN2(K ALL_TAC)(CONJUNCTS_THEN2
    (MP_TAC o SPECL[`name:kname`;`levels:klevel list`])(K ALL_TAC))) THEN
   ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC]] THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`ctx:source_nest_ctx`;`child:source_pos_tree`;
    `prog:source_nest_hole list`;`f:num->kexpr option`;`p:source_block_shape`;`tys:kexpr list`;
    `major:source_target_major`;`name:kname`;`levels:klevel list`;`leaf:kexpr`;
    `LENGTH(source_majorArgs major)`;`d:num`;`dt:num`]SOURCE_POS_NODE_OPENED_KEY_COMPARISON) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_k53_named_child_key_theorems=["SOURCE_POS_K53_NAMED_CHILD_KEY",SOURCE_POS_K53_NAMED_CHILD_KEY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 NAMED CHILD KEY VERIFIED] %s\n%!" name)source_positivity_k53_named_child_key_theorems;;
