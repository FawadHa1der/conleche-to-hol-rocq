(* Actual positivity-path opening and successful K.53 execution together
   give the executed class comparison at the restored named or hole key.
   The caller does not supply a normalized-field selection witness. *)
open Con_leche;;
open Source_positivity_k53_opened_leaf;;
open Source_target_k53_shape;;
open Source_k53_restored_key_match;;
open Source_canonical_return_head;;
let SOURCE_POS_K53_CLASS_MATCH = prove
 (`!r env p tys major ctx prog d nf leafDepth leaf roots f dt field tele majDom walked ys result.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   source_hiAt ctx(LENGTH prog)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) ==>
   leafDepth=d+LENGTH tele /\
   (!name levels. getAppFn leaf=EConst name levels ==>
    source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
     levels(MAP(source_replaceFVars(source_fieldOpenImages f d dt))
      (source_take(LENGTH(source_majorArgs major))(getAppArgs leaf)))=INR T) /\
   (!slot ty name levels saved. getAppFn leaf=EFVar slot ty /\
    source_fieldOpenImages f d dt slot=SOME(mkAppN(EConst name levels)saved) /\
    LENGTH saved=LENGTH(source_majorArgs major) ==>
    source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
     levels saved=INR T)`,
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
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;CONJ_TAC] THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
     `tele:kexpr list`;`majDom:kexpr`;`field:kexpr`;`walked:kexpr`;`dt:num`;`ys:kexpr list`;`result:kexpr`;
     `actual:kexpr`;`source_fieldOpenImages f d dt`;`leaf:kexpr`;`name:kname`;`levels:klevel list`]
      SOURCE_K53_RESTORED_NAMED_KEY) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
     `tele:kexpr list`;`majDom:kexpr`;`field:kexpr`;`walked:kexpr`;`dt:num`;`ys:kexpr list`;`result:kexpr`;
     `actual:kexpr`;`source_fieldOpenImages f d dt`;`leaf:kexpr`;`slot:num`;`ty:kexpr`;`name:kname`;
     `levels:klevel list`;`saved:kexpr list`]SOURCE_K53_RESTORED_HOLE_KEY) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]]);;
let source_positivity_k53_class_match_theorems=["SOURCE_POS_K53_CLASS_MATCH",SOURCE_POS_K53_CLASS_MATCH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 CLASS MATCH VERIFIED] %s\n%!" name)source_positivity_k53_class_match_theorems;;
