(* Extract a single indexed family of bounds from the actual sequential
   field induction. The payload universe bounds are supplied separately
   by the accepted field sort checks. *)
open Con_leche;;
open Source_nested_telescope_steps;;
open Source_field_checked;;
open Source_hole_telescope;;
open Set_theory_universe;;
let SOURCE_NESTED_FIELD_INVARIANTS = new_definition
 `source_nestedFieldInvariants S ctx prog d fields af <=>
   (!i nf. source_nthOption fields i=SOME nf ==>
      source_nestedBoundInvariant ctx prog(d+i)nf(af i)) /\
   (!i rho. LENGTH fields<=i ==> af i rho=st_empty S)`;;
let SOURCE_NESTED_FIELD_INVARIANTS_PUSH = prove
 (`!S ctx prog d nf fields B af.
   source_nestedBoundInvariant ctx prog d nf B /\
   source_nestedFieldInvariants S ctx prog(SUC d)fields af ==>
   source_nestedFieldInvariants S ctx prog d(CONS nf fields)(source_boundPush B af)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_FIELD_INVARIANTS] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  CONJ_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;SOURCE_BOUND_PUSH;ADD_CLAUSES] THEN
    ASM_MESON_TAC[injectivity "option"];
    INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_BOUND_PUSH;LENGTH;LE_SUC;CONJUNCT1 LE;NOT_SUC] THEN
    ASM_MESON_TAC[]]);;
let SOURCE_NESTED_TELESCOPE_EXTRACT = prove
 (`!fields S cval env phi ctx w prog d q r. SetTheory S /\
   source_nestedTelescopeSteps S cval env phi ctx w prog d fields q r /\
   source_fieldsBoundOn S cval env phi w r(source_readFields d fields) ==>
   ?af. source_nestedFieldInvariants S ctx prog d fields af /\
    (!i rho. source_smallAt S w(af i rho)) /\
    source_teleAcc S cval env phi w af 0 q r(source_readFields d fields)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `\i:num. \rho:num->V. st_empty S` THEN
    REWRITE_TAC[SOURCE_NESTED_FIELD_INVARIANTS;SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option";
      SOURCE_READ_FIELDS;SOURCE_TELE_ACC;SOURCE_SMALL_AT] THEN
    ASM_SIMP_TAC[ST_EMPTY_CORE;st_mem;st_tg;C_EMPTY_MEM_TG;GSYM SET_THEORY];
    POP_ASSUM(LABEL_TAC "extract_tail") THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_NESTED_TELESCOPE_STEPS;SOURCE_READ_FIELDS] THEN STRIP_TAC THEN
    USE_THEN "extract_tail"(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
     `phi:kname->num`;`ctx:source_nest_ctx`;`w:num`;`prog:source_nest_hole list`;`SUC d`;
     `source_shiftOcc q`;`source_underBoth S cval env phi r(source_readAt d h)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FIELDS_BOUND_ON_TAIL];ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `af:num->(num->V)->V` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `source_boundPush (B:(num->V)->V)af` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_NESTED_FIELD_INVARIANTS_PUSH THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    CONJ_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_BOUND_PUSH];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_TELE_ACC;SOURCE_BOUND_PUSH] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_FIELD_SIZE];
      UNDISCH_TAC `source_fieldsBoundOn S cval env phi w r(CONS(source_readAt d h)(source_readFields(SUC d)t))` THEN
      REWRITE_TAC[SOURCE_FIELDS_BOUND_ON;SOURCE_FIELD_BOUNDS;SOURCE_SMALL_AT] THEN MESON_TAC[];
      MATCH_MP_TAC SOURCE_TELE_ACC_REINDEX THEN
      MAP_EVERY EXISTS_TAC[`af:num->(num->V)->V`;`0`] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES;SOURCE_BOUND_PUSH]]]);;
let source_nested_telescope_extract_theorems=[
 "SOURCE_NESTED_FIELD_INVARIANTS_PUSH",SOURCE_NESTED_FIELD_INVARIANTS_PUSH;
 "SOURCE_NESTED_TELESCOPE_EXTRACT",SOURCE_NESTED_TELESCOPE_EXTRACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED TELESCOPE EXTRACT VERIFIED] %s\n%!" name)source_nested_telescope_extract_theorems;;
