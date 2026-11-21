(* Constructor induction retains the executed crest, telescope derivation
   and return guard together with its derived telescope monotonicity. This
   is the constructor induction conclusion consumed by the frame case. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_node_frames;;
open Source_positivity_empty_monotone;;
open Source_nested_variable_types;;
open Source_nested_telescope_context;;
open Source_variable_type_context;;
open Source_positivity_monotone_context;;
let SOURCE_POS_CTOR_MONO = new_definition
 `source_posCtorMono S cval env phi r ctx prog hi us ds names holes cv nf <=>
   ?crest ty u ks nds body ts.
    source_nameNodup(cv_lparams cv) /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
    source_posDeriv r env ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts /\
    source_nestResHead body /\
    ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi x)(getAppArgs body) /\
    (!rel. source_frame hi crest /\ source_posMonoContext S ctx prog hi rel /\
     source_nestedVariableTypes S cval env phi rel hi crest ==>
     source_teleMono S cval env phi rel(source_readFields hi nds))`;;
let SOURCE_POS_CTOR_MONO_BUILD = prove
 (`!S cval env phi r ctx prog hi us ds names holes cv nf crest ty u ks nds body ts.
   source_nameNodup(cv_lparams cv) /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_call_infer r env hi crest=INR ty /\ source_ensureSort r env hi ty=INR u /\
   source_posDeriv r env ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts /\
   source_nestResHead body /\
   ALL(\x. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi x)(getAppArgs body) /\
   (!rel. source_frame hi crest /\ source_posMonoContext S ctx prog hi rel /\
    source_nestedVariableTypes S cval env phi rel hi crest ==>
    source_teleMono S cval env phi rel(source_readFields hi nds)) ==>
   source_posCtorMono S cval env phi r ctx prog hi us ds names holes cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_CTOR_MONO] THEN
  MAP_EVERY EXISTS_TAC[`crest:kexpr`;`ty:kexpr`;`u:klevel`;`ks:source_nest_kind list`;`nds:kexpr list`;
   `body:kexpr`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_EMPTY_CTORS_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!S cval env phi r ctx prog d kb e kind nf ts.
   source_posEmptyCtorsJ S cval env phi r ctx(SourcePosField prog d kb e kind nf)(ts:source_pos_tree list) <=> T) /\
  (!S cval env phi r ctx prog base n j cur ks nds body ts.
   source_posEmptyCtorsJ S cval env phi r ctx(SourcePosTele prog base n j cur ks nds body)ts <=> T) /\
  (!S cval env phi r ctx prog hi us ds names holes cs ts.
   source_posEmptyCtorsJ S cval env phi r ctx(SourcePosCtors prog hi us ds names holes cs)ts <=>
    ts=[] ==> !cv nf. MEM(cv,nf)cs ==> source_posCtorMono S cval env phi r ctx prog hi us ds names holes cv nf) /\
  (!S cval env phi r ctx prog us ds grp ts.
   source_posEmptyCtorsJ S cval env phi r ctx(SourcePosFrame prog us ds grp)ts <=> T)`;;
let SOURCE_POS_DERIV_EMPTY_CTORS = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==>
   !S cval phi. SetTheory S /\ source_callsSound S cval env phi r ==>
    source_posEmptyCtorsJ S cval env phi r ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_STRONG_INDUCT THEN REWRITE_TAC[SOURCE_POS_EMPTY_CTORS_J;MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ts:source_pos_tree list=[] /\ ts':source_pos_tree list=[]` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[APPEND_EQ_NIL];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`cv0:constant_val`;`nf0:num`] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [SUBGOAL_THEN `cv0:constant_val=cv /\ nf0:num=nf` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PAIR_EQ];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_POS_CTOR_MONO_BUILD THEN
    MAP_EVERY EXISTS_TAC[`crest:kexpr`;`ty:kexpr`;`sv:klevel`;`ks:source_nest_kind list`;`nds:kexpr list`;
     `body:kexpr`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `rel:(num->V)->(num->V)->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
     `ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;`nf:num`;`0`;`crest:kexpr`;
     `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`rel:(num->V)->(num->V)->bool`]
      SOURCE_POS_EMPTY_TELE_MONO) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[SOURCE_NESTED_VARIABLE_TYPED];
    FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL[`cv0:constant_val`;`nf0:num`]) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_POS_EMPTY_CTORS_MONO = prove
 (`!S cval env phi r ctx prog hi us ds names holes cs cv nf.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posDeriv r env ctx(SourcePosCtors prog hi us ds names holes cs)[] /\ MEM(cv,nf)cs ==>
   source_posCtorMono S cval env phi r ctx prog hi us ds names holes cv nf`,
  MESON_TAC[SOURCE_POS_DERIV_EMPTY_CTORS;SOURCE_POS_EMPTY_CTORS_J]);;
let source_positivity_monotone_constructors_theorems=[
 "SOURCE_POS_CTOR_MONO_BUILD",SOURCE_POS_CTOR_MONO_BUILD;
 "SOURCE_POS_DERIV_EMPTY_CTORS",SOURCE_POS_DERIV_EMPTY_CTORS;
 "SOURCE_POS_EMPTY_CTORS_MONO",SOURCE_POS_EMPTY_CTORS_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY MONOTONE CONSTRUCTORS VERIFIED] %s\n%!" name)source_positivity_monotone_constructors_theorems;;
