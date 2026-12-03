(* Actual named and hole keys retain the generated callee's name.
   This supplements the independent level/parameter comparison results. *)
open Con_leche;;
open Source_positivity_k53_restored_head;;
open Source_restored_leaf_shape;;
open Source_hole_restored_arity;;
open Source_nest_syntax;;
open Source_canonical_return_head;;
let SOURCE_POS_K53_KEY_NAMES = prove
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
   (!name us. getAppFn leaf=EConst name us ==> name=source_majorInd major) /\
   (!slot ty name us saved. getAppFn leaf=EFVar slot ty /\
    source_fieldOpenImages f d dt slot=SOME(mkAppN(EConst name us)saved) ==> name=source_majorInd major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
    `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
    `roots:source_pos_tree list`;`f:num->kexpr option`;`dt:num`;`field:kexpr`;`tele:kexpr list`;`majDom:kexpr`;
    `walked:kexpr`;`ys:kexpr list`;`result:kexpr`]SOURCE_POS_K53_RESTORED_CLASS_HEAD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_TAC `levels:klevel list`)] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `getAppFn(source_replaceFVars(source_fieldOpenImages f d dt)leaf)=EConst name us` ASSUME_TAC THENL
     [MP_TAC(SPECL[`leaf:kexpr`;`source_fieldOpenImages f d dt`;`name:kname`;`us:klevel list`]
       SOURCE_RESTORED_NAMED_LEAF) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;SIMP_TAC[]];ALL_TAC] THEN
    MP_TAC(TRANS(SYM(ASSUME `getAppFn(source_replaceFVars(source_fieldOpenImages f d dt)leaf)=EConst name us`))
     (ASSUME `getAppFn(source_replaceFVars(source_fieldOpenImages f d dt)leaf)=EConst(source_majorInd major)levels`)) THEN
    REWRITE_TAC[injectivity "kexpr"] THEN SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `getAppFn(source_replaceFVars(source_fieldOpenImages f d dt)leaf)=EConst name us` ASSUME_TAC THENL
     [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
      ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS_MKAPPN;SOURCE_REPLACE_FVARS;SOURCE_MKAPPN_HEAD;getAppFn];ALL_TAC] THEN
    MP_TAC(TRANS(SYM(ASSUME `getAppFn(source_replaceFVars(source_fieldOpenImages f d dt)leaf)=EConst name us`))
     (ASSUME `getAppFn(source_replaceFVars(source_fieldOpenImages f d dt)leaf)=EConst(source_majorInd major)levels`)) THEN
    REWRITE_TAC[injectivity "kexpr"] THEN SIMP_TAC[]]);;
let source_positivity_k53_key_names_theorems=["SOURCE_POS_K53_KEY_NAMES",SOURCE_POS_K53_KEY_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 KEY NAMES VERIFIED] %s\n%!" name)source_positivity_k53_key_names_theorems;;
