(* The source recursive lambda denotes application of its selected named
   recursor to the same prefix, indices and major as the recorded call row. *)
open Con_leche;;
open Source_generated_rule_calls;;
open Source_rule_prefix_values;;
open Source_reading_lambdas;;
open Source_graph_hypothesis_value;;
open Source_quot_lift;;
let SOURCE_NAMED_CALL_HYPOTHESIS = new_definition
 `source_namedCallHypothesis S cval env phi rho prefix fields q name us=
   source_holeFamily S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))
    (\args. spine_apps S(interp S cval env(EConst name us)phi rho)
      (APPEND prefix(APPEND
        (MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))(FST(SND(SND q))))
        [interp S cval env(SND(SND(SND q)))phi(source_callValuation rho prefix fields args)])))`;;
let SOURCE_RULE_IH_BODY = prove
 (`!g recOf us x fvs ws i t tele vs indices name ih.
   source_getDefault(source_ctorKinds x)i SourceFieldOrdinary=SourceFieldRecursive t tele /\
   source_ihParts g t tele(source_getDefault ws i(EBVar 0))(LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   recOf t=SOME name /\ source_ruleIH g recOf us x fvs ws i=SOME(SOME ih) ==>
   ih=source_closeLams(MAP source_fvarTypeD vs)(LENGTH(source_genPrefix g)+source_ctorNumFields x)
     (mkAppN(EConst name us)(APPEND(source_rulePrefixVars g)(APPEND indices[mkAppN(source_getDefault fvs i(EBVar 0))vs])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_ruleIH g recOf us x fvs ws i=SOME(SOME ih)` THEN
  ASM_REWRITE_TAC[SOURCE_RULE_IH;SOURCE_OPTION_BIND;FST;SND;GSYM SOURCE_RULE_PREFIX_VARS;injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_NAMED_CALL_LAMBDA_READING = prove
 (`!g domains indices applied name us tag S cval env phi rho prefix fields.
   let d=LENGTH(source_genPrefix g)+LENGTH(fields:V list) in
   let body=mkAppN(EConst name us)(APPEND(source_rulePrefixVars g)(APPEND indices[applied])) in
   source_boundVariables(source_genParams g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\
   source_rawFieldFrames d(MAP source_eraseFVarTys domains) /\
   source_fvarRange body<=d+LENGTH domains /\ source_bvarBound body=0 ==>
   interp S cval env(source_readAt d(source_closeLams domains d body))phi(source_consValues(APPEND prefix fields)rho)=
   source_namedCallHypothesis S cval env phi rho prefix fields
    ((tag:num),source_readFields d domains,MAP(source_readAt(d+LENGTH domains))indices,source_readAt(d+LENGTH domains)applied)name us`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_READ_CLOSE_LAMS_BOUNDS;SOURCE_MK_LAMS_READING] THEN
  REWRITE_TAC[SOURCE_NAMED_CALL_HYPOTHESIS;FST;SND] THEN MATCH_MP_TAC SOURCE_HOLE_FAMILY_CONGR THEN
  X_GEN_TAC `args:V list` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `LENGTH(args:V list)=LENGTH(domains:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH;SOURCE_READ_FIELDS_LENGTH];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_QUOT_READ_CONSTANT;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;MAP_APPEND;MAP;
    SOURCE_CALL_VALUATION] THEN
  SUBGOAL_THEN `interp S cval env(EConst name us)phi(source_consValues args(source_consValues(APPEND prefix fields)rho))=
    interp S cval env(EConst name us)phi rho` SUBST1_TAC THENL [REWRITE_TAC[interp];ALL_TAC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`prefix:V list`;`APPEND(fields:V list)args`]SOURCE_RULE_PREFIX_VALUES) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;SOURCE_CONS_VALUES_APPEND;ADD_ASSOC]);;
let source_rule_ih_reading_theorems=[
 "SOURCE_RULE_IH_BODY",SOURCE_RULE_IH_BODY;
 "SOURCE_NAMED_CALL_LAMBDA_READING",SOURCE_NAMED_CALL_LAMBDA_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RULE IH READING VERIFIED] %s\n%!" name)source_rule_ih_reading_theorems;;
