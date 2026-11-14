(* The real large-elimination guard constructs proof-field semantics for
   nonindexed constructors. Indexed constructors retain a separate recovery
   obligation; their non-Prop fields are not incorrectly erased here. *)
open Con_leche;;
open Source_large_prop_runs;;
open Source_proof_fields;;
open Source_open_field_bounds;;
let SOURCE_FRAMED_CHECKED_PROP = prove
 (`!S cval env phi r d A rho. SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho d A /\
   (?ty u. source_call_infer r env d A=INR ty /\ source_ensureSort r env d ty=INR u /\ uc_equiv u LZero=SOME T) ==>
   st_mem S(interp S cval env(source_readAt d A)phi rho)(st_univ S 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `d:num`;`A:kexpr`;`ty:kexpr`;`u:klevel`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_CHECKED_FIELD_UNIVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `Level_eval phi u=0` SUBST1_TAC THENL
   [MP_TAC(SPECL[`u:klevel`;`LZero`]UC_EQUIV_SOUND) THEN ASM_REWRITE_TAC[LEVEL_EVAL] THEN MESON_TAC[];
    SIMP_TAC[st_typeU]]);;
let SOURCE_OPEN_PROOF_FIELDS = prove
 (`!n S cval env phi r e d fvs body rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\ source_proofFieldChecked r env d fvs ==>
   source_proofFields S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN
    MESON_TAC[MAP;SOURCE_READ_FIELDS;SOURCE_PROOF_FIELDS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC)ASSUME_TAC)))) THEN
  SUBGOAL_THEN `fvs=CONS(EFVar d a0)(FST(q:kexpr list#kexpr))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_proofFieldChecked r env d(CONS(EFVar d a0)(FST(q:kexpr list#kexpr)))` THEN
  REWRITE_TAC[SOURCE_PROOF_FIELD_CHECKED;SOURCE_FVAR_TYPE] THEN STRIP_TAC THEN
  REWRITE_TAC[MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_PROOF_FIELDS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_CHECKED_PROP THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_DOMAIN THEN EXISTS_TAC `a1:kexpr` THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];ALL_TAC] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`source_inst1(EFVar d a0)0 a1`;`SUC d`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`;
    `vpush x rho`]) THEN ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_NONINDEXED_PROOF_FIELDS = prove
 (`!n S cval env phi r e d fvs body rho s us.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_checkStructFieldSortsI r env T T s d fvs[]n=INR us ==>
   source_proofFields S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_OPEN_PROOF_FIELDS THEN
  MAP_EVERY EXISTS_TAC[`n:num`;`r:source_calls`;`e:kexpr`;`body:kexpr`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NONINDEXED_LARGE_PROP_FIELDS THEN MAP_EVERY EXISTS_TAC[`s:klevel`;`us:klevel list`] THEN
  MP_TAC(SPECL[`n:num`;`e:kexpr`;`d:num`;`fvs:kexpr list`;`body:kexpr`]SOURCE_OPEN_PIS_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;
let source_large_prop_fields_theorems=[
 "SOURCE_FRAMED_CHECKED_PROP",SOURCE_FRAMED_CHECKED_PROP;
 "SOURCE_OPEN_PROOF_FIELDS",SOURCE_OPEN_PROOF_FIELDS;
 "SOURCE_CHECKED_NONINDEXED_PROOF_FIELDS",SOURCE_CHECKED_NONINDEXED_PROOF_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE LARGE PROP FIELDS VERIFIED] %s\n%!" name)source_large_prop_fields_theorems;;
