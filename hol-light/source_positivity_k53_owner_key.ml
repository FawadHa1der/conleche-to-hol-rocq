(* An inherited recursive hole restores the exact owner key. Actual K.53
   success consequently supplies the owner's executed class comparison. *)
open Con_leche;;
open Source_positivity_k53_class_match;;
open Source_positivity_owner_opened_image;;
let SOURCE_POS_K53_OWNER_KEY = prove
 (`!r env p tys major ctx prog d nf leafDepth leaf roots f dt field tele majDom walked ys result ts rows b i owner h normalEnv ty.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   source_hiAt ctx(LENGTH prog)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\
   prog=source_posAnc(source_posIndexedNode rows b) /\
   source_posOwnerOrigin ts ctx rows b i owner /\
   source_nthOption(REVERSE prog)i=SOME h /\
   source_posNodeFrame r normalEnv ctx(source_posIndexedNode rows owner) /\
   getAppFn leaf=EFVar(source_hiAt ctx 0+i)ty /\
   LENGTH(source_keyArgs(source_posKey(source_posIndexedNode rows owner)))=LENGTH(source_majorArgs major) ==>
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    (source_keyLevels(source_posKey(source_posIndexedNode rows owner)))(MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc(source_posIndexedNode rows owner))))
      (source_keyArgs(source_posKey(source_posIndexedNode rows owner))))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fieldOpenImages f d dt(source_hiAt ctx 0+i)=
    SOME(mkAppN(EConst(source_keyName(source_holeKey h))
      (source_keyLevels(source_posKey(source_posIndexedNode rows owner))))
     (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc(source_posIndexedNode rows owner))))
      (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ts:source_pos_tree list`;`ctx:source_nest_ctx`;`rows:(source_pos_tree#num#num)list`;
     `b:num`;`i:num`;`owner:num`;`h:source_nest_hole`;`r:source_calls`;`normalEnv:kenv`;`f:num->kexpr option`;
     `d:num`;`dt:num`]SOURCE_POS_OWNER_OPENED_IMAGE_EXACT) THEN
    REWRITE_TAC[GSYM(ASSUME `prog=source_posAnc(source_posIndexedNode rows b)`)] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
    `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
    `roots:source_pos_tree list`;`f:num->kexpr option`;`dt:num`;`field:kexpr`;`tele:kexpr list`;`majDom:kexpr`;
    `walked:kexpr`;`ys:kexpr list`;`result:kexpr`]SOURCE_POS_K53_CLASS_MATCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(CONJUNCTS_THEN2(K ALL_TAC)(CONJUNCTS_THEN2(K ALL_TAC)
    (MP_TAC o SPECL[`source_hiAt ctx 0+i`;`ty:kexpr`;`source_keyName(source_holeKey h)`;
     `source_keyLevels(source_posKey(source_posIndexedNode rows owner))`;`MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc(source_posIndexedNode rows owner))))
      (source_keyArgs(source_posKey(source_posIndexedNode rows owner)))`]))) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH_MAP];DISCH_THEN ACCEPT_TAC]]);;
let source_positivity_k53_owner_key_theorems=["SOURCE_POS_K53_OWNER_KEY",SOURCE_POS_K53_OWNER_KEY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 OWNER KEY VERIFIED] %s\n%!" name)source_positivity_k53_owner_key_theorems;;
