(* Actual literal validation and positivity's return guard yield exactly the
   value support needed by the prior carrier's returned index. *)
open Con_leche;;
open Source_literal_opening;;
let SOURCE_LITERALS_TERM = prove
 (`!e env. source_literalsResolved env e ==>
   source_termLiterals(\l. ALL(source_resolved env)(source_literalNames l))e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_LITERALS_RESOLVED;SOURCE_TERM_LITERALS] THEN MESON_TAC[]);;
let SOURCE_CHECKED_OPENED_LITERALS_PRIOR = prove
 (`!mode r env p isRec out cvs p1 cv names us ds holes crest nf hi vars body.
   source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkConstantVal(source_core mode)out cv=INR T /\ source_boundVariables(APPEND ds holes) /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_openPisAtFvars nf crest hi=SOME(vars,body) ==>
   source_termLiterals(\l. ALL(source_resolved env)(source_literalNames l))body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_TERM_LITERALS_OPEN THEN
  MAP_EVERY EXISTS_TAC[`nf:num`;`crest:kexpr`;`hi:num`;`vars:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_TERM_LITERALS_CREST THEN
  MAP_EVERY EXISTS_TAC[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
    `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`] THEN ASM_REWRITE_TAC[SOURCE_TERM_LITERALS_LEVELS] THEN
  MATCH_MP_TAC SOURCE_LITERALS_TERM THEN MATCH_MP_TAC SOURCE_CHECKED_FORMER_LITERAL_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
    `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_RETURN_VALUE_SUPPORT = prove
 (`!env out names lo hi d body.
   source_nestResHead body /\ source_returnNames out 0 body /\
   ALL(\a. ~source_nestOcc names lo hi a)(getAppArgs body) /\
   source_termLiterals(\l. ALL(source_resolved env)(source_literalNames l))body /\
   (!n. ~MEM n names /\ source_resolved out n ==> source_resolved env n) ==>
   ALL(source_valueResolved env)(MAP(source_readAt d)(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_piResult body=body` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_RES_PI_RESULT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_constsResolve out(source_eraseFVarTys a))(getAppArgs body)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_returnNames out 0 body` THEN ASM_REWRITE_TAC[SOURCE_RETURN_NAMES;SOURCE_DROP_ZERO];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_termLiterals(\l. ALL(source_resolved env)(source_literalNames l)))(getAppArgs body)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_TERM_LITERALS_ARGS];ALL_TAC] THEN
  REWRITE_TAC[ALL_MAP;o_DEF;SOURCE_READ_AT;SOURCE_VALUE_RESOLVED_CLOSE] THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_VALUE_SUPPORT_PULLBACK THEN
  MAP_EVERY EXISTS_TAC[`out:kenv`;`names:kname list`;`lo:num`;`hi:num`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;
let SOURCE_ACCEPTED_RETURN_VALUE_SUPPORT = prove
 (`!mode r env p isRec out cvs p1 cv names us ds holes crest nf hi vars body lo d.
   source_storedResolved env env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkConstantVal(source_core mode)out cv=INR T /\ source_boundVariables(APPEND ds holes) /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_openPisAtFvars nf crest hi=SOME(vars,body) /\ source_nestResHead body /\ source_returnNames out 0 body /\
   ALL(\a. ~source_nestOcc(source_memberNames p1)lo hi a)(getAppArgs body) ==>
   ALL(source_valueResolved env)(MAP(source_readAt d)(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RETURN_VALUE_SUPPORT THEN
  MAP_EVERY EXISTS_TAC[`out:kenv`;`source_memberNames p1`;`lo:num`;`hi:num`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_OPENED_LITERALS_PRIOR THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
      `cvs:constant_val list`;`p1:source_block_shape`;`cv:constant_val`;`names:kname list`;`us:klevel list`;
      `ds:kexpr list`;`holes:kexpr list`;`crest:kexpr`;`nf:num`;`hi:num`;`vars:kexpr list`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_RESOLVED] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_OUTSIDE]]);;
let source_return_value_support_theorems=[
 "SOURCE_LITERALS_TERM",SOURCE_LITERALS_TERM;
 "SOURCE_CHECKED_OPENED_LITERALS_PRIOR",SOURCE_CHECKED_OPENED_LITERALS_PRIOR;
 "SOURCE_RETURN_VALUE_SUPPORT",SOURCE_RETURN_VALUE_SUPPORT;
 "SOURCE_ACCEPTED_RETURN_VALUE_SUPPORT",SOURCE_ACCEPTED_RETURN_VALUE_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RETURN VALUE SUPPORT VERIFIED] %s\n%!" name)source_return_value_support_theorems;;
