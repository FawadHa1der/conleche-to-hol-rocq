(* The retained normalized constructor type receives its field arity
   directly from the executed callback loop and actual closing operation. *)
open Con_leche;;
open Source_checked_field_leaf_arity;;
open Source_leaf_arity_telescope;;
open Source_nf_caller;;
let SOURCE_CHECKED_FIELDS_LEAF_ARITY = prove
 (`!nf r env ctx fuel prog base j crest st ks nds body st' n cv caps ps fs s cs.
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) /\
   source_nestContainer ctx n=SOME(LENGTH ps,cs) /\ source_hiAt ctx(LENGTH prog)<=base /\
   source_nestFields(source_nestPos r env ctx fuel)prog base nf j crest st=INR(ks,(nds,(body,st'))) ==>
   ALL(\nd. source_fieldLeafArity(source_ctxNames ctx)n(LENGTH ps+LENGTH fs)
      (source_replaceFVars(source_nestHoleImg ctx prog)nd))nds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `nd:kexpr` THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_FIELD_LEAF_ARITY] THEN
  X_GEN_TAC `us:klevel list` THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[MEM_EXISTS_EL](ASSUME `MEM(nd:kexpr)nds`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(SPECL[`nf:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`fuel:num`;
   `prog:source_nest_hole list`;`base:num`;`j:num`;`crest:kexpr`;`st:source_nest_state`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`l:num`;`nd:kexpr`;
   `n:kname`;`us:klevel list`;`cv:constant_val`;`caps:ind_caps`;`ps:kexpr list`;`fs:kexpr list`;
   `s:klevel`;`cs:(constant_val#num)list`]SOURCE_CHECKED_FIELD_LEAF_ARITY) THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_RUN]);;
let SOURCE_EXECUTED_NF_PREFIX_ARITY = prove
 (`!nf r env ctx fuel prog hi crest st ks nds body st' n cv caps ps fs s cs us ds ctor.
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) /\
   source_nestContainer ctx n=SOME(LENGTH ps,cs) /\ source_hiAt ctx(LENGTH prog)<=hi /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) ==>
   source_leafPrefixArity nf(source_ctxNames ctx)n(LENGTH ps+LENGTH fs)
    (source_nfType(source_nestCtorNf ctx prog hi us ds ctor nds body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=nf` (SUBST1_TAC o SYM) THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NEST_CTOR_NF;SOURCE_NFTYPE] THEN
  MATCH_MP_TAC SOURCE_CLOSED_TELESCOPE_LEAF_ARITY THEN CONJ_TAC THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_NEST_HOLE_IMG_OUTSIDE THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `hi:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(SPECL[`nf:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`fuel:num`;
     `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;
     `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;
     `n:kname`;`cv:constant_val`;`caps:ind_caps`;`ps:kexpr list`;`fs:kexpr list`;
     `s:klevel`;`cs:(constant_val#num)list`]SOURCE_CHECKED_FIELDS_LEAF_ARITY) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NF_CALLER_DEPTH = prove
 (`!ctx css rootHoles prog hi us ds names holes cv nf.
   source_nfCaller ctx css rootHoles prog hi us ds names holes cv nf ==>
   source_hiAt ctx(LENGTH prog)=hi`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NF_CALLER] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_HI_AT;LENGTH;LENGTH_APPEND;LENGTH_REVERSE;LENGTH_MAP] THEN
  REWRITE_TAC[ADD_AC]);;
let source_nf_field_arity_theorems=[
 "SOURCE_CHECKED_FIELDS_LEAF_ARITY",SOURCE_CHECKED_FIELDS_LEAF_ARITY;
 "SOURCE_EXECUTED_NF_PREFIX_ARITY",SOURCE_EXECUTED_NF_PREFIX_ARITY;
 "SOURCE_NF_CALLER_DEPTH",SOURCE_NF_CALLER_DEPTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF FIELD ARITY VERIFIED] %s\n%!" name)source_nf_field_arity_theorems;;
