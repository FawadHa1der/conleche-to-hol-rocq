(* K.53 executes in its actual comparison environment; the resulting
   syntactic index provenance can be interpreted in an independently
   chosen historical environment. No environment equality is assumed. *)
open Con_leche;;
open Source_positivity_k53_opened_leaf;;
open Source_target_k53_shape;;
open Source_target_parameter_bounds;;
open Source_target_params;;
open Source_ih_restored_indices;;
open Source_canonical_return_head;;
let SOURCE_POS_K53_IH_RESTORED_INDICES_AT = prove
 (`!r env p tys major ctx prog d nf leafDepth leaf roots f dt field tele majDom walked ys result g t indices
   S cval evalEnv phi depth target.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   source_hiAt ctx(LENGTH prog)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\
   source_ihParts g t(LENGTH tele)walked dt=SOME(ys,indices) /\
   major=source_getDefault(source_genClasses g)t source_defaultMajor ==>
   MAP(\a. interp S cval evalEnv(source_readAt depth a)phi target)indices=
    MAP(\a. interp S cval evalEnv(source_readAt depth a)phi target)
     (source_drop(LENGTH(source_majorArgs major))(getAppArgs(source_replaceFVars(source_fieldOpenImages f d dt)leaf)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
   `tele:kexpr list`;`majDom:kexpr`;`field:kexpr`]SOURCE_TARGET_K53_SHAPE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `levels:klevel list`
    (X_CHOOSE_THEN `majorLevels:klevel list`(X_CHOOSE_THEN `params:kexpr list` STRIP_ASSUME_TAC))))] THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0)(params:kexpr list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`source_majorOpeners major`;
     `source_majorLevels major`;`source_majorArgs major`;`levels:klevel list`;`params:kexpr list`]
     SOURCE_TARGET_CLASS_PARAMETER_BOUNDS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(params:kexpr list)=LENGTH(source_majorArgs major)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`source_majorOpeners major`;
     `source_majorLevels major`;`source_majorArgs major`;`levels:klevel list`;`params:kexpr list`]
     SOURCE_TARGET_CLASS_MATCH_LEVELS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2)];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
   `roots:source_pos_tree list`;`f:num->kexpr option`;`dt:num`;`field:kexpr`;`tele:kexpr list`;
   `mkAppN(EConst name levels)(APPEND params(source_drop(source_majorNumParams major)(getAppArgs majDom)))`;
   `name:kname`;`levels:klevel list`;`walked:kexpr`;`ys:kexpr list`;`result:kexpr`]SOURCE_POS_K53_OPENED_LEAF) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[SOURCE_MKAPPN_HEAD;getAppFn];
    DISCH_THEN(X_CHOOSE_THEN `restoredName:kname`(X_CHOOSE_THEN `restoredLevels:klevel list`
     (X_CHOOSE_THEN `actual:kexpr` STRIP_ASSUME_TAC)))] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`evalEnv:kenv`;`phi:kname->num`;`target:num->V`;`depth:num`;
   `g:source_class_gen`;`t:num`;`LENGTH(tele:kexpr list)`;`walked:kexpr`;`dt:num`;`ys:kexpr list`;`indices:kexpr list`;
   `tele:kexpr list`;`majDom:kexpr`;`params:kexpr list`;`name:kname`;`levels:klevel list`;`name:kname`;
   `majorLevels:klevel list`;`field:kexpr`;`actual:kexpr`;`source_fieldOpenImages f d dt`;`leaf:kexpr`]
   SOURCE_IH_RESTORED_INDEX_VALUES) THEN
  REWRITE_TAC[GSYM(ASSUME `major=source_getDefault(source_genClasses g)t source_defaultMajor`)] THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[ASSUME `LENGTH(params:kexpr list)=LENGTH(source_majorArgs major)`] THEN DISCH_THEN ACCEPT_TAC]);;
let source_positivity_k53_ih_indices_at_theorems=["SOURCE_POS_K53_IH_RESTORED_INDICES_AT",SOURCE_POS_K53_IH_RESTORED_INDICES_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 IH INDICES AT VERIFIED] %s\n%!" name)source_positivity_k53_ih_indices_at_theorems;;
