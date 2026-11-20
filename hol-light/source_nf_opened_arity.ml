(* The generator opens the retained checked constructor with the actual
   declared fresh variables; no normalized-field arity witness is supplied. *)
open Con_leche;;
open Source_nf_field_arity;;
let SOURCE_PREFIX_OPENED_DOMS_ARITY = prove
 (`!nf names n arity e declared d xs result es.
   source_leafPrefixArity nf names n arity e /\
   source_openPisAtFvars nf declared d=SOME(xs,result) /\
   source_targetPiDomsWith xs e=SOME es ==>
   ALL(source_fieldLeafArity names n arity)es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_TARGET_DOMS_LEAF_ARITY THEN MAP_EVERY EXISTS_TAC[`xs:kexpr list`;`e:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_PIS_FRESH_VARIABLES THEN MAP_EVERY EXISTS_TAC[`nf:num`;`declared:kexpr`;`d:num`;`result:kexpr`] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `LENGTH(xs:kexpr list)=nf` SUBST1_TAC THENL
     [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ASM_REWRITE_TAC[]]]);;
let SOURCE_EXECUTED_NF_OPENED_ARITY = prove
 (`!nf r env ctx fuel prog hi crest st ks nds body st' n cv caps ps fs s cs us ds ctor declared d xs result es.
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) /\
   source_nestContainer ctx n=SOME(LENGTH ps,cs) /\ source_hiAt ctx(LENGTH prog)<=hi /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) /\
   source_openPisAtFvars nf declared d=SOME(xs,result) /\
   source_targetPiDomsWith xs(source_nfType(source_nestCtorNf ctx prog hi us ds ctor nds body))=SOME es ==>
   ALL(source_fieldLeafArity(source_ctxNames ctx)n(LENGTH ps+LENGTH fs))es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_PREFIX_OPENED_DOMS_ARITY THEN
  MAP_EVERY EXISTS_TAC[`nf:num`;`source_nfType(source_nestCtorNf ctx prog hi us ds ctor nds body)`;
   `declared:kexpr`;`d:num`;`xs:kexpr list`;`result:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SPECL[`nf:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`fuel:num`;
   `prog:source_nest_hole list`;`hi:num`;`crest:kexpr`;`st:source_nest_state`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;
   `n:kname`;`cv:constant_val`;`caps:ind_caps`;`ps:kexpr list`;`fs:kexpr list`;`s:klevel`;
   `cs:(constant_val#num)list`;`us:klevel list`;`ds:kexpr list`;`ctor:constant_val`]SOURCE_EXECUTED_NF_PREFIX_ARITY) THEN
  ASM_REWRITE_TAC[]);;
let source_nf_opened_arity_theorems=[
 "SOURCE_PREFIX_OPENED_DOMS_ARITY",SOURCE_PREFIX_OPENED_DOMS_ARITY;
 "SOURCE_EXECUTED_NF_OPENED_ARITY",SOURCE_EXECUTED_NF_OPENED_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF OPENED ARITY VERIFIED] %s\n%!" name)source_nf_opened_arity_theorems;;
