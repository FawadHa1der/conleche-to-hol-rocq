(* Dependent domain equality follows the checked derivation one field at
   a time, retaining the original annotations used to open the tail. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_derivation_reading;;
open Source_positivity_telescope_shape;;
open Source_positivity_node_frames;;
open Source_normal_telescope;;
open Source_field_reading_equality;;
open Source_crest_field_reading;;
let SOURCE_POS_TELE_READING_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!S cval env phi prog dep kb e kind nf.
   source_posTeleReadingJ S cval env phi(SourcePosField prog dep kb e kind nf) <=> T) /\
  (!S cval env phi prog base n j cur ks nds body.
   source_posTeleReadingJ S cval env phi(SourcePosTele prog base n j cur ks nds body) <=>
   !rho fvs tail. source_framedTypeAt S cval env phi rho(base+j)cur /\
    source_openPisAtFvars n cur(base+j)=SOME(fvs,tail) ==>
    source_fieldsEqual S cval env phi rho(source_readFields(base+j)nds)
      (source_readFields(base+j)(MAP source_fvarTypeD fvs))) /\
  (!S cval env phi prog hi us ds names holes cs.
   source_posTeleReadingJ S cval env phi(SourcePosCtors prog hi us ds names holes cs) <=> T) /\
  (!S cval env phi prog us ds grp.
   source_posTeleReadingJ S cval env phi(SourcePosFrame prog us ds grp) <=> T)`;;
let SOURCE_POS_DERIV_TELE_READING = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==>
   !S cval phi. SetTheory S /\ source_callsSound S cval env phi r ==> source_posTeleReadingJ S cval env phi j`,
  MATCH_MP_TAC SOURCE_POS_DERIV_STRONG_INDUCT THEN REWRITE_TAC[SOURCE_POS_TELE_READING_J] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN SUBGOAL_THEN `fvs:kexpr list=[]` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[];REWRITE_TAC[MAP;SOURCE_READ_FIELDS;SOURCE_FIELDS_EQUAL]];
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC[`rho:num->V`;`fvs:kexpr list`;`tail:kexpr`] THEN
    REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `opened:kexpr list#kexpr` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `fvs=CONS(EFVar(base+j)a)(FST(opened:kexpr list#kexpr))` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(base+j)a` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_DOMAIN THEN EXISTS_TAC `b:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
     `prog:source_nest_hole list`;`base+j`;`0`;`a:kexpr`;`k:source_nest_kind`;`nd:kexpr`;`ts:source_pos_tree list`;`rho:num->V`]
      SOURCE_POS_FIELD_READING) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `LENGTH(nds:kexpr list)=n /\ LENGTH(FST(opened:kexpr list#kexpr))=n` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_POS_TELE_SHAPE];ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;PAIR]];ALL_TAC] THEN
    ASM_REWRITE_TAC[MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_FIELDS_EQUAL_CONS;SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_framedTypeAt S cval env phi(vpush x rho)(SUC(base+j))(source_inst1(EFVar(base+j)a)0 b)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_MESON_TAC[];ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL[`vpush x(rho:num->V)`;`FST(opened:kexpr list#kexpr)`;`SND(opened:kexpr list#kexpr)`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;PAIR]]);;
let SOURCE_POS_TELE_FIELDS = prove
 (`!S cval env phi r ctx prog hi nf crest ks nds body ts rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho hi crest /\
   source_posDeriv r env ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts ==>
   source_fieldsEqual S cval env phi rho(source_readFields hi nds)(source_readCtorFields hi nf crest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`hi:num`;`nf:num`;`0`;
   `crest:kexpr`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`ts:source_pos_tree list`]SOURCE_POS_TELE_SHAPE) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readCtorFields hi nf crest=source_readFields hi(MAP source_fvarTypeD fvs)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_OPENED_CTOR_FIELDS THEN EXISTS_TAC `body:kexpr` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`SourcePosTele prog hi nf 0 crest ks nds body`;`ts:source_pos_tree list`]
    SOURCE_POS_DERIV_TELE_READING) THEN ASM_REWRITE_TAC[SOURCE_POS_TELE_READING_J;ADD_CLAUSES] THEN ASM_MESON_TAC[]);;
let source_positivity_telescope_reading_theorems=[
 "SOURCE_POS_DERIV_TELE_READING",SOURCE_POS_DERIV_TELE_READING;
 "SOURCE_POS_TELE_FIELDS",SOURCE_POS_TELE_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY TELESCOPE READING VERIFIED] %s\n%!" name)source_positivity_telescope_reading_theorems;;
