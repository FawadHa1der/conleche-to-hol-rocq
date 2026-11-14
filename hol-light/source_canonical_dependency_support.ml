(* The dependencies ignored by nestOcc are tracked independently.  Both
   literal signatures and projection tags survive the actual canonical
   substitution; its placeholder images introduce neither kind of dependency. *)
open Con_leche;;
open Source_canonical_annotation_support;;
open Source_projection_input_support;;
let SOURCE_EXTERNAL_DEPENDENCIES = new_definition
 `source_externalDependencies env e <=> source_termProjections env e /\
   source_termLiterals(\l. ALL(source_resolved env)(source_literalNames l))e`;;
let SOURCE_RAW_EXTERNAL_SUPPORT = prove
 (`!e env. source_constsResolve env e ==> source_externalDependencies env e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_EXTERNAL_DEPENDENCIES;
    SOURCE_TERM_PROJECTIONS;SOURCE_TERM_LITERALS] THEN MESON_TAC[]);;
let SOURCE_LITERAL_EXTERNAL_SUPPORT = prove
 (`!e env. source_literalsResolved env e ==>
   source_termLiterals(\l. ALL(source_resolved env)(source_literalNames l))e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_LITERALS_RESOLVED;SOURCE_TERM_LITERALS] THEN MESON_TAC[]);;
let SOURCE_EXTERNAL_LEVELS_SUPPORT = prove
 (`!e env ks vs. source_externalDependencies env(source_instantiateLevels ks vs e) <=> source_externalDependencies env e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_EXTERNAL_DEPENDENCIES;SOURCE_INSTANTIATELEVELS;
    SOURCE_TERM_PROJECTIONS;SOURCE_TERM_LITERALS] THEN MESON_TAC[]);;
let SOURCE_EXTERNAL_INST_SUPPORT = prove
 (`!e env v k. source_externalDependencies env e /\ source_externalDependencies env v ==>
   source_externalDependencies env(source_inst1 v k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_EXTERNAL_DEPENDENCIES;SOURCE_INST1;SOURCE_TERM_PROJECTIONS;SOURCE_TERM_LITERALS] THEN
  REPEAT STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_TERM_PROJECTIONS;SOURCE_TERM_LITERALS]) THEN ASM_MESON_TAC[]);;
let SOURCE_EXTERNAL_INST_PIS_SUPPORT = prove
 (`!args e env tail. ALL(source_externalDependencies env)args /\ source_externalDependencies env e /\
   source_instPisWith args e=SOME tail ==> source_externalDependencies env tail`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option";ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h 0 a1`;`env:kenv`;`tail:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_EXTERNAL_INST_SUPPORT THEN
  ASM_MESON_TAC[SOURCE_EXTERNAL_DEPENDENCIES;SOURCE_TERM_PROJECTIONS;SOURCE_TERM_LITERALS]);;
let SOURCE_EXTERNAL_REPLACE_APPS_SUPPORT = prove
 (`!e env f b n. (!c us v. f c us=SOME v ==> source_externalDependencies env v) /\ source_externalDependencies env e ==>
   source_externalDependencies env(source_replaceApps f b n e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_EXTERNAL_DEPENDENCIES;SOURCE_TERM_PROJECTIONS;SOURCE_TERM_LITERALS] THEN REPEAT STRIP_TAC THEN
  TRY(fun ((_,w)as g) ->
    if can(find_term(fun t -> type_of t= `:kexpr option`))w then failwith "option branch" else ASM_MESON_TAC[] g) THEN
  (fun ((_,w)as g) ->
    (DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
      (ISPEC (find_term(fun t -> type_of t= `:kexpr option`)w) (cases "option")) THEN
     ASM_REWRITE_TAC[SOURCE_TERM_PROJECTIONS;SOURCE_TERM_LITERALS] THEN ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN])g));;
let SOURCE_CANON_CREST_EXTERNAL_SUPPORT = prove
 (`!env names us n ty crest. source_externalDependencies env ty /\ source_nestCanonCrest names us n ty=SOME crest ==>
   source_externalDependencies env crest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_CREST;SOURCE_OPTION_MAP_SOME] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_EXTERNAL_REPLACE_APPS_SUPPORT THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_CANON_SUB_RESOLVES;SOURCE_RAW_EXTERNAL_SUPPORT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_EXTERNAL_INST_PIS_SUPPORT THEN MAP_EVERY EXISTS_TAC[`source_nestPhs n`;`ty:kexpr`] THEN
  ASM_REWRITE_TAC[SOURCE_NEST_PHS;ALL_MAP;o_DEF;SOURCE_EXTERNAL_DEPENDENCIES;SOURCE_TERM_PROJECTIONS;SOURCE_TERM_LITERALS;ALL_T]);;
let SOURCE_UNIFORM_SUPPORT_PULLBACK = prove
 (`!e env out names. source_constsResolve out e /\ ~source_nestOcc names 0 0 e /\
   source_annotationsResolve env e /\ source_externalDependencies env e /\
   (!n. ~MEM n names /\ source_resolved out n ==> source_resolved env n) ==> source_constsResolve env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_NEST_OCC;LT;DE_MORGAN_THM;SOURCE_ANNOTATIONS_RESOLVE;
    SOURCE_EXTERNAL_DEPENDENCIES;SOURCE_TERM_PROJECTIONS;SOURCE_TERM_LITERALS] THEN MESON_TAC[]);;
let source_canonical_dependency_support_theorems=[
 "SOURCE_RAW_EXTERNAL_SUPPORT",SOURCE_RAW_EXTERNAL_SUPPORT;
 "SOURCE_LITERAL_EXTERNAL_SUPPORT",SOURCE_LITERAL_EXTERNAL_SUPPORT;
 "SOURCE_EXTERNAL_LEVELS_SUPPORT",SOURCE_EXTERNAL_LEVELS_SUPPORT;
 "SOURCE_EXTERNAL_INST_SUPPORT",SOURCE_EXTERNAL_INST_SUPPORT;
 "SOURCE_EXTERNAL_INST_PIS_SUPPORT",SOURCE_EXTERNAL_INST_PIS_SUPPORT;
 "SOURCE_EXTERNAL_REPLACE_APPS_SUPPORT",SOURCE_EXTERNAL_REPLACE_APPS_SUPPORT;
 "SOURCE_CANON_CREST_EXTERNAL_SUPPORT",SOURCE_CANON_CREST_EXTERNAL_SUPPORT;
 "SOURCE_UNIFORM_SUPPORT_PULLBACK",SOURCE_UNIFORM_SUPPORT_PULLBACK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CANONICAL DEPENDENCY SUPPORT VERIFIED] %s\n%!" name)source_canonical_dependency_support_theorems;;
