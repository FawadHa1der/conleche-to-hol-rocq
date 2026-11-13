(* Existing literal guards survive the exact erased canonical crest and
   parameter/field openings. Free-variable annotations contribute no terms. *)
open Con_leche;;
open Source_value_support;;
let SOURCE_TERM_LITERALS_ERASE = prove
 (`!e P. source_termLiterals P(source_eraseFVarTys e) <=> source_termLiterals P e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_TERM_LITERALS;SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[]);;
let SOURCE_TERM_LITERALS_LEVELS = prove
 (`!e P ks us. source_termLiterals P(source_instantiateLevels ks us e) <=> source_termLiterals P e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_TERM_LITERALS;SOURCE_INSTANTIATELEVELS] THEN MESON_TAC[]);;
let SOURCE_TERM_LITERALS_LIFT = prove
 (`!e P n k. source_termLiterals P(liftN n k e) <=> source_termLiterals P e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_TERM_LITERALS;liftN] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_TERM_LITERALS]) THEN ASM_MESON_TAC[]);;
let SOURCE_TERM_LITERALS_INST = prove
 (`!e P v k. source_termLiterals P e /\ source_termLiterals P v ==> source_termLiterals P(source_inst1 v k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_TERM_LITERALS;SOURCE_INST1] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_TERM_LITERALS;SOURCE_TERM_LITERALS_LIFT]) THEN ASM_MESON_TAC[]);;
let SOURCE_TERM_LITERALS_PIS = prove
 (`!args e P tail. ALL(source_termLiterals P)args /\ source_termLiterals P e /\
   source_instPisWith args e=SOME tail ==> source_termLiterals P tail`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option";ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL;SOURCE_TERM_LITERALS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h 0 a1`;`P:kliteral->bool`;`tail:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_TERM_LITERALS_INST THEN ASM_REWRITE_TAC[]);;
let SOURCE_TERM_LITERALS_APPS = prove
 (`!e P f b n. (!c us v. f c us=SOME v ==> source_termLiterals P v) /\ source_termLiterals P e ==>
   source_termLiterals P(source_replaceApps f b n e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_TERM_LITERALS] THEN REPEAT STRIP_TAC THEN
  TRY(fun ((_,w)as g) ->
    if can(find_term(fun t -> type_of t= `:kexpr option`))w then failwith "option branch" else ASM_MESON_TAC[] g) THENL
   [DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)(ISPEC `source_appHole f b n(EConst a0 a1)`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_TERM_LITERALS] THEN ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN];
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)(ISPEC `source_appHole f b n(EApp a0 a1)`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_TERM_LITERALS] THEN ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN]]);;
let SOURCE_TERM_LITERALS_CREST = prove
 (`!P names us ds holes cty crest. source_termLiterals P cty /\ source_boundVariables(APPEND ds holes) /\
   source_nestCrest names us ds holes cty=SOME crest ==> source_termLiterals P crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;`cty:kexpr`;`crest:kexpr`]
    SOURCE_CREST_ERASED_CANONICAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `opened:kexpr` STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC I[GSYM SOURCE_TERM_LITERALS_ERASE] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_TERM_LITERALS_APPS THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[SOURCE_TERM_LITERALS];
    REWRITE_TAC[SOURCE_TERM_LITERALS_ERASE] THEN MATCH_MP_TAC SOURCE_TERM_LITERALS_PIS THEN
    MAP_EVERY EXISTS_TAC[`source_nestPhs(LENGTH(ds:kexpr list))`;`cty:kexpr`] THEN
    ASM_REWRITE_TAC[SOURCE_NEST_PHS;ALL_MAP;o_DEF;SOURCE_TERM_LITERALS;ALL_T]]);;
let SOURCE_TERM_LITERALS_OPEN = prove
 (`!n P e d vars tail. source_termLiterals P e /\ source_openPisAtFvars n e d=SOME(vars,tail) ==>
   source_termLiterals P tail`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`
    (X_CHOOSE_THEN `more:kexpr list` STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_TERM_LITERALS_INST THEN
  ASM_MESON_TAC[SOURCE_TERM_LITERALS]);;
let SOURCE_TERM_LITERALS_ARGS = prove
 (`!e P. source_termLiterals P e ==> ALL(source_termLiterals P)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_TERM_LITERALS;getAppArgs;ALL;ALL_APPEND] THEN MESON_TAC[]);;
let source_literal_opening_theorems=[
 "SOURCE_TERM_LITERALS_ERASE",SOURCE_TERM_LITERALS_ERASE;
 "SOURCE_TERM_LITERALS_LEVELS",SOURCE_TERM_LITERALS_LEVELS;
 "SOURCE_TERM_LITERALS_LIFT",SOURCE_TERM_LITERALS_LIFT;
 "SOURCE_TERM_LITERALS_INST",SOURCE_TERM_LITERALS_INST;
 "SOURCE_TERM_LITERALS_PIS",SOURCE_TERM_LITERALS_PIS;
 "SOURCE_TERM_LITERALS_APPS",SOURCE_TERM_LITERALS_APPS;
 "SOURCE_TERM_LITERALS_CREST",SOURCE_TERM_LITERALS_CREST;
 "SOURCE_TERM_LITERALS_OPEN",SOURCE_TERM_LITERALS_OPEN;
 "SOURCE_TERM_LITERALS_ARGS",SOURCE_TERM_LITERALS_ARGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE LITERAL OPENING VERIFIED] %s\n%!" name)source_literal_opening_theorems;;
