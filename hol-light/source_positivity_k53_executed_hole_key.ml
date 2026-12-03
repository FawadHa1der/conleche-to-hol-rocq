(* A restored hole's exact opened image determines both the executed
   callee name and the level/parameter comparison accepted by K.53. *)
open Con_leche;;
open Source_positivity_k53_class_match;;
open Source_positivity_k53_key_names;;
let SOURCE_POS_K53_EXECUTED_HOLE_KEY = prove
 (`!r env p tys major ctx prog d nf leafDepth leaf roots f dt field tele majDom walked ys result slot ty name levels saved.
   source_posScopedPath ctx prog d nf leafDepth leaf /\ source_posFieldLeaf ctx prog leaf roots /\
   source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))leaf /\
   source_hiAt ctx(LENGTH prog)<=d /\
   (!i h. f i=SOME h ==> source_bvarBound h=0) /\
   (!i. i<source_hiAt ctx(LENGTH prog) ==> f i=source_nestHoleImg ctx prog i) /\
   source_eraseFVarTys field=source_eraseFVarTys(source_replaceFVars f nf) /\
   source_targetK53 r env p tys major tele majDom field=INR T /\
   source_stripPis(LENGTH tele)walked=SOME(tele,majDom) /\
   source_openPisAtFvars(LENGTH tele)walked dt=SOME(ys,result) /\ source_classLeafAt major majDom /\
   getAppFn leaf=EFVar slot ty /\
   source_fieldOpenImages f d dt slot=SOME(mkAppN(EConst name levels)saved) /\
   LENGTH saved=LENGTH(source_majorArgs major) ==>
   name=source_majorInd major /\
   source_targetClassMatch r env p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
    levels saved=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
     `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
     `roots:source_pos_tree list`;`f:num->kexpr option`;`dt:num`;`field:kexpr`;`tele:kexpr list`;`majDom:kexpr`;
     `walked:kexpr`;`ys:kexpr list`;`result:kexpr`]SOURCE_POS_K53_KEY_NAMES) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(MP_TAC o SPECL[`slot:num`;`ty:kexpr`;`name:kname`;`levels:klevel list`;`saved:kexpr list`] o CONJUNCT2) THEN
     ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]];
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`major:source_target_major`;
     `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`d:num`;`nf:kexpr`;`leafDepth:num`;`leaf:kexpr`;
     `roots:source_pos_tree list`;`f:num->kexpr option`;`dt:num`;`field:kexpr`;`tele:kexpr list`;`majDom:kexpr`;
     `walked:kexpr`;`ys:kexpr list`;`result:kexpr`]SOURCE_POS_K53_CLASS_MATCH) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(MP_TAC o SPECL[`slot:num`;`ty:kexpr`;`name:kname`;`levels:klevel list`;`saved:kexpr list`] o CONJUNCT2 o CONJUNCT2) THEN
     ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]]]);;
let source_positivity_k53_executed_hole_key_theorems=["SOURCE_POS_K53_EXECUTED_HOLE_KEY",SOURCE_POS_K53_EXECUTED_HOLE_KEY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY K53 EXECUTED HOLE KEY VERIFIED] %s\n%!" name)source_positivity_k53_executed_hole_key_theorems;;
