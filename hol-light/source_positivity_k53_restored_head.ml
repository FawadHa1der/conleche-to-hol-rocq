(* Actual K.53 field checking plus the classifier's head guard selects
   the restored leaf's generated major name, with no semantic converse. *)
open Con_leche;;
open Source_positivity_k53_opened_leaf;;
open Source_target_k53_shape;;
open Source_k53_restored_class_name;;
open Source_canonical_return_head;;
let SOURCE_POS_K53_RESTORED_CLASS_HEAD = prove
 (`!r env p tys major ctx prog d nf leafDepth leaf roots f dt field tele majDom walked ys result.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   source_hiAt ctx(LENGTH prog)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\ source_classLeafAt major majDom ==>
   ?levels. getAppFn(source_replaceFVars(source_fieldOpenImages f d dt)leaf)=EConst(source_majorInd major)levels`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
   `tele:kexpr list`;`majDom:kexpr`;`field:kexpr`]SOURCE_TARGET_K53_SHAPE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `us:klevel list`
   (X_CHOOSE_THEN `majorLevels:klevel list`(X_CHOOSE_THEN `params:kexpr list` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
   `roots:source_pos_tree list`;`f:num->kexpr option`;`dt:num`;`field:kexpr`;`tele:kexpr list`;
   `mkAppN(EConst n us)(APPEND params(source_drop(source_majorNumParams major)(getAppArgs majDom)))`;
   `n:kname`;`us:klevel list`;`walked:kexpr`;`ys:kexpr list`;`result:kexpr`]SOURCE_POS_K53_OPENED_LEAF) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[SOURCE_MKAPPN_HEAD;getAppFn];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `name0:kname`(X_CHOOSE_THEN `levels0:klevel list`
   (X_CHOOSE_THEN `actual:kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(name0:kname)=source_majorInd major` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
     `tele:kexpr list`;`majDom:kexpr`;`field:kexpr`;`walked:kexpr`;`dt:num`;`ys:kexpr list`;`result:kexpr`;
     `actual:kexpr`;`source_replaceFVars(source_fieldOpenImages f d dt)leaf`;`name0:kname`;`levels0:klevel list`]
     SOURCE_K53_RESTORED_CLASS_NAME) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  EXISTS_TAC `levels0:klevel list` THEN
  REWRITE_TAC[GSYM(ASSUME `(name0:kname)=source_majorInd major`)] THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_k53_restored_head_theorems=["SOURCE_POS_K53_RESTORED_CLASS_HEAD",SOURCE_POS_K53_RESTORED_CLASS_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 RESTORED HEAD VERIFIED] %s\n%!" name)source_positivity_k53_restored_head_theorems;;
