(* Actual accepted sort checks bound the reopened dependent fields in the
   block universe, using each field's satisfying annotation context. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_context;;
open Source_iota_fit;;
open Source_semantic_services;;
open Source_block_telescope;;
open Source_hole_telescope;;
open Source_field_towers;;
open Source_type_context;;
open Source_field_sort_semantics;;
open Source_field_checked;;
let SOURCE_FRAMED_CHECKED_BOUND = prove
 (`!S cval env phi r d s A rho. SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho d A /\
   (?ty u. source_call_infer r env d A=INR ty /\ source_ensureSort r env d ty=INR u /\ uc_leq u s=SOME T) ==>
   st_mem S(interp S cval env(source_readAt d A)phi rho)(st_tg S(Level_eval phi s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S(interp S cval env(source_readAt d A)phi rho)(st_typeU S(Level_eval phi u))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
      `d:num`;`A:kexpr`;`ty:kexpr`;`u:klevel`;`Gamma:kexpr list`;`rho:num->V`] SOURCE_CHECKED_FIELD_UNIVERSE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_TYPEU_WITHIN_TG THEN EXISTS_TAC `Level_eval phi u` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[UC_LEQ_SOUND]);;
let SOURCE_OPEN_FIELDS_BOUNDS = prove
 (`!n S cval env phi r e d fvs body s rho. SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho d e /\ source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_fieldChecked r env d s fvs ==>
   source_fieldBounds S cval env phi rho(Level_eval phi s)(source_readFields d(MAP source_fvarTypeD fvs))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN
    MESON_TAC[MAP;SOURCE_READ_FIELDS;SOURCE_FIELD_BOUNDS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC)ASSUME_TAC)))) THEN
  SUBGOAL_THEN `fvs=CONS(EFVar d a0)(FST(q:kexpr list#kexpr))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_fieldChecked r env d s(CONS(EFVar d a0)(FST(q:kexpr list#kexpr)))` THEN
  REWRITE_TAC[SOURCE_FIELD_CHECKED;SOURCE_FVAR_TYPE] THEN STRIP_TAC THEN
  REWRITE_TAC[MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_FIELD_BOUNDS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_CHECKED_BOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_DOMAIN THEN EXISTS_TAC `a1:kexpr` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`source_inst1(EFVar d a0)0 a1`;`SUC d`;`FST(q:kexpr list#kexpr)`;
    `SND(q:kexpr list#kexpr)`;`s:klevel`;`vpush x rho`]) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_REWRITE_TAC[]);;
let source_open_field_bounds_theorems = [
 "SOURCE_FRAMED_CHECKED_BOUND",SOURCE_FRAMED_CHECKED_BOUND;
 "SOURCE_OPEN_FIELDS_BOUNDS",SOURCE_OPEN_FIELDS_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE OPEN FIELD BOUNDS VERIFIED] %s\n%!" name)source_open_field_bounds_theorems;;
