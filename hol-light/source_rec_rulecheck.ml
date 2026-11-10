(* Generated rule validation at the constructor and rule-less recursor stores. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_declaration_checks;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_class_records;;
open Source_class_generate;;
let SOURCE_STRIP_LAMS = new_recursive_definition num_RECURSION
 `(!e. source_stripLams 0 e=SOME([],e)) /\
  (!n e. source_stripLams(SUC n)e=match e with ELam dom body ->
   source_optionMap(\q. (CONS dom(FST q),SND q))(source_stripLams n body) | _ -> NONE)`;;
let SOURCE_MK_LAMS = new_recursive_definition list_RECURSION
 `(!body. source_mkLams [] body=body) /\ (!a xs body. source_mkLams(CONS a xs)body=ELam a(source_mkLams xs body))`;;
let SOURCE_CLASS_RULE_OK = new_definition
 `source_classRuleOk r envT envR cv n gen=
   source_bind(source_guard(source_bvarBound gen=0 /\ ~source_hasFvar gen)SourceInternal SourceLooseVariable)(\unused.
   source_bind(source_guard(source_exprParams(cv_lparams cv)gen)SourceInternal SourceUndeclaredLevel)(\unused.
   source_bind(source_guard(source_constsResolve envR gen)
     (if source_mentionsConst source_sorryAxName gen then SourceUnsupported else SourceInvalid)SourceUnresolvedConstant)(\unused.
   source_bind(source_call_infer r envR 0 gen)(\unused.
   source_bind(source_unwrap SourceInternal SourceCtorTelescope(source_stripLams n gen))(\q.
   source_bind(source_guard(ALL(source_constsResolve envT)(FST q))
     (if source_mentionsConst source_sorryAxName gen then SourceUnsupported else SourceInvalid)SourceUnresolvedConstant)(\unused. INR gen))))))`;;
let SOURCE_CLASS_RULES_OK = new_recursive_definition list_RECURSION
 `(!r envT envR g recOf cv c. source_classRulesOk r envT envR g recOf cv c []=INR []) /\
  (!x xs r envT envR g recOf cv c. source_classRulesOk r envT envR g recOf cv c(CONS x xs)=
   source_bind(source_unwrap SourceInvalid SourceMissingContainer(source_classGenRule g recOf(MAP LParam(cv_lparams cv))c x))(\gen.
   source_bind(source_classRuleOk r envT envR cv(source_genNumParams g+LENGTH(source_genSlots g)+source_ctorNumFields x)gen)(\rule.
   source_bind(source_classRulesOk r envT envR g recOf cv c xs)(\rs. INR(CONS rule rs)))))`;;
let SOURCE_CLASS_RECS_RULES_OK = new_recursive_definition list_RECURSION
 `(!r envT envR g recOf cs. source_classRecsRulesOk r envT envR g recOf [] cs=INR []) /\
  (!cv cvs r envT envR g recOf cs. source_classRecsRulesOk r envT envR g recOf(CONS cv cvs)cs=
   match cs with [] -> INR [] | CONS c rest ->
    source_bind(source_classRulesOk r envT envR g recOf cv c(source_getDefault(source_genCtors g)c []))(\rhss.
    source_bind(source_classRecsRulesOk r envT envR g recOf cvs rest)(\xs.
     INR(CONS(cv,source_getDefault(source_genClasses g)c source_defaultMajor,rhss)xs))))`;;
let SOURCE_STRIP_LAMS_REBUILD = prove
 (`!n e bs body. source_stripLams n e=SOME(bs,body) ==> LENGTH bs=n /\ source_mkLams bs body=e`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRIP_LAMS;injectivity "option";PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) SUBST_ALL_TAC) THEN REWRITE_TAC[LENGTH;SOURCE_MK_LAMS];
    REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_STRIP_LAMS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `LENGTH(FST(q:kexpr list#kexpr))=n /\ source_mkLams(FST q)(SND q)=a1` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`a1:kexpr`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`] (ASSUME
       `!e bs body. source_stripLams n e=SOME(bs,body) ==> LENGTH bs=n /\ source_mkLams bs body=e`)) THEN
      ASM_REWRITE_TAC[PAIR];
      RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN ASM_REWRITE_TAC[LENGTH;SOURCE_MK_LAMS]]]);;
let SOURCE_CLASS_RULE_RUN = prove
 (`!r envT envR cv n gen out. source_classRuleOk r envT envR cv n gen=INR out <=>
   out=gen /\ source_bvarBound gen=0 /\ ~source_hasFvar gen /\ source_exprParams(cv_lparams cv)gen /\
   source_constsResolve envR gen /\ ?ty ds body. source_call_infer r envR 0 gen=INR ty /\
    source_stripLams n gen=SOME(ds,body) /\ ALL(source_constsResolve envT)ds`,
  REWRITE_TAC[SOURCE_CLASS_RULE_OK;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;injectivity "sum";EXISTS_PAIR_THM;FST;SND] THEN MESON_TAC[]);;
let SOURCE_CLASS_RULE_TELESCOPE = prove
 (`!r envT envR cv n gen out. source_classRuleOk r envT envR cv n gen=INR out ==>
   out=gen /\ ?ds body. LENGTH ds=n /\ source_mkLams ds body=gen /\ ALL(source_constsResolve envT)ds`,
  REWRITE_TAC[SOURCE_CLASS_RULE_RUN] THEN MESON_TAC[SOURCE_STRIP_LAMS_REBUILD]);;
let SOURCE_CLASS_RULES_LENGTH = prove
 (`!xs r envT envR g recOf cv c out. source_classRulesOk r envT envR g recOf cv c xs=INR out ==> LENGTH out=LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_RULES_OK;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN ASM_MESON_TAC[LENGTH]);;
let SOURCE_CLASS_RECS_RULES_LENGTH = prove
 (`!cvs cs r envT envR g recOf out. source_classRecsRulesOk r envT envR g recOf cvs cs=INR out ==>
   LENGTH out=LENGTH(source_zip cvs cs)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_ZIP;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LENGTH];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_ZIP] THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum"] THEN REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[LENGTH] THEN ASM_MESON_TAC[]]);;
let source_rec_rulecheck_theorems = [
 "SOURCE_STRIP_LAMS_REBUILD",SOURCE_STRIP_LAMS_REBUILD;
 "SOURCE_CLASS_RULE_RUN",SOURCE_CLASS_RULE_RUN;
 "SOURCE_CLASS_RULE_TELESCOPE",SOURCE_CLASS_RULE_TELESCOPE;
 "SOURCE_CLASS_RULES_LENGTH",SOURCE_CLASS_RULES_LENGTH;
 "SOURCE_CLASS_RECS_RULES_LENGTH",SOURCE_CLASS_RECS_RULES_LENGTH];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REC RULECHECK VERIFIED] %s\n%!" name)source_rec_rulecheck_theorems;;
