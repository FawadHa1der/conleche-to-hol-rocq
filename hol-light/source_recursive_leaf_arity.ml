(* Exact restored recursive-leaf arity follows by fuel induction over the
   actual checker, using the selected stored former's raw telescope. *)
open Con_leche;;
open Source_recursive_leaf_dispatch;;
open Source_restored_leaf_shape;;
open Source_restored_product_arity;;
let SOURCE_NEST_POS_STORED_LEAF_ARITY = prove
 (`!fuel r env ctx prog dep kb e st q n us cv caps ps fs s cs.
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) /\
   source_nestContainer ctx n=SOME(LENGTH ps,cs) /\
   source_hiAt ctx(LENGTH prog)<=dep /\
   source_nestPos r env ctx fuel prog dep kb e st=INR q /\
   ~source_kindOrdinary(FST q) /\
   getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q))))=EConst n us ==>
   LENGTH(getAppArgs(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND q)))))=
    LENGTH ps+LENGTH fs`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];POP_ASSUM(LABEL_TAC "IH")] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]
    SOURCE_NEST_POS_RECURSIVE_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC))) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`
      (X_CHOOSE_THEN `qr:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `source_nestHoleImg ctx prog dep=NONE` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NEST_HOLE_IMG_OUTSIDE];ALL_TAC] THEN
    SUBGOAL_THEN `getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state))))))=EConst n us`
      ASSUME_TAC THENL
     [MP_TAC(SPECL[`FST(SND(qr:source_nest_kind#(kexpr#source_nest_state)))`;
        `source_nestHoleImg ctx prog`;`dep:num`;`0`;`n:kname`;`us:klevel list`]SOURCE_RESTORED_ABSTRACT_PI_HEAD_REVERSE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))))=EConst n us` THEN
      ASM_REWRITE_TAC[FST;SND;SOURCE_REPLACE_FVARS;SOURCE_PI_RESULT];ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH(getAppArgs(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state)))))))=LENGTH(ps:kexpr list)+LENGTH(fs:kexpr list)`
      ASSUME_TAC THENL
     [USE_THEN "IH"(MATCH_MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
        `SUC dep`;`SUC kb`;`source_inst1(EFVar dep A)0 B`;`st:source_nest_state`;
        `qr:source_nest_kind#(kexpr#source_nest_state)`;`n:kname`;`us:klevel list`;`cv:constant_val`;`caps:ind_caps`;
        `ps:kexpr list`;`fs:kexpr list`;`s:klevel`;`cs:(constant_val#num)list`]) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `dep:num` THEN ASM_REWRITE_TAC[LE;LE_REFL];
        UNDISCH_TAC `~source_kindOrdinary(FST(q:source_nest_kind#(kexpr#source_nest_state)))` THEN
        ASM_REWRITE_TAC[FST]];ALL_TAC] THEN REMOVE_THEN "IH"(K ALL_TAC) THEN
    ASM_REWRITE_TAC[FST;SND;SOURCE_REPLACE_FVARS;SOURCE_PI_RESULT] THEN
    ASM_SIMP_TAC[SOURCE_RESTORED_ABSTRACT_PI_ARGS];
    REMOVE_THEN "IH"(K ALL_TAC) THEN POP_ASSUM DISJ_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)) THEN
      MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
        `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;
        `w:kexpr`;`i:num`;`ty:kexpr`]SOURCE_NEST_POS_HOLE_RUN) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`w:kexpr`;`i:num`;`ty:kexpr`;`h:source_nest_hole`]
        SOURCE_RESTORED_HOLE_PI_ARITY) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `source_keyName(source_holeKey h)=n` ASSUME_TAC THENL
       [UNDISCH_TAC `getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))))=EConst n us` THEN
        ASM_REWRITE_TAC[injectivity "kexpr"] THEN MESON_TAC[];ALL_TAC] THEN
      SUBGOAL_THEN `source_nestArity ctx n=LENGTH(ps:kexpr list)+LENGTH(fs:kexpr list)` ASSUME_TAC THENL
       [MATCH_MP_TAC SOURCE_STORED_NEST_ARITY THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`cv:constant_val`;`caps:ind_caps`;`s:klevel`] THEN
        ASM_REWRITE_TAC[];ASM_MESON_TAC[]];
      FIRST_X_ASSUM(X_CHOOSE_THEN `m:kname`(X_CHOOSE_THEN `vs:klevel list`
        (X_CHOOSE_THEN `out:source_nest_kind#source_nest_state` STRIP_ASSUME_TAC))) THEN
      MP_TAC(SPECL[`w:kexpr`;`source_nestHoleImg ctx prog`;`m:kname`;`vs:klevel list`]SOURCE_RESTORED_NAMED_LEAF) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `m:kname=n` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))))=EConst n us` THEN
        ASM_REWRITE_TAC[injectivity "kexpr"] THEN MESON_TAC[];ALL_TAC] THEN
      MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`source_nestPos r env ctx fuel`;
        `prog:source_nest_hole list`;`kb:num`;`n:kname`;`vs:klevel list`;`getAppArgs w`;`st:source_nest_state`;
        `out:source_nest_kind#source_nest_state`;`cv:constant_val`;`caps:ind_caps`;`LENGTH(ps:kexpr list)`;
        `cs:(constant_val#num)list`;`ps:kexpr list`;`fs:kexpr list`;`s:klevel`]SOURCE_NEST_CONT_STORED_INDEX_COUNT) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]);;
let source_recursive_leaf_arity_theorems=["SOURCE_NEST_POS_STORED_LEAF_ARITY",SOURCE_NEST_POS_STORED_LEAF_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE LEAF ARITY VERIFIED] %s\n%!" name)source_recursive_leaf_arity_theorems;;
