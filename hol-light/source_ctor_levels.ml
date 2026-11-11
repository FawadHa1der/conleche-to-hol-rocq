(* Every concrete tagged constructor fibre belongs to the strict universe.
   Field bounds are needed only for positive payload levels; the Prop fibre
   follows from the primitive truth-value construction. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_types;;
open Set_model_ops;;
open Set_model_taggedsum;;
open Source_guarded_types;;
open Source_ctor_sums;;
let SOURCE_SUM_FIBRE_TYPED = prove
 (`!S cval env phi w iw rho fss ess idx j. SetTheory S /\
   (!j fs. source_nthOption fss j=SOME fs /\ ~(w=0) ==>
     source_fieldBounds S cval env phi rho w fs) ==>
   st_mem S(source_sumFibre S cval env phi w iw rho fss ess idx j)(st_typeU S w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_SUM_FIBRE] THEN
  MP_TAC(ISPEC `source_nthOption(fss:(kexpr list)list)j`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `fs:kexpr list` ASSUME_TAC)) THEN
  ASM_SIMP_TAC[ST_EMPTY_MEM_TYPEU] THEN
  MATCH_MP_TAC SOURCE_CTOR_FIBRE_TYPED THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`j:num`;`fs:kexpr list`]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_BLOCK_FIBRE_STRICT = prove
 (`!S cval env phi w iw rho fss ess idx. SetTheory S /\
   (!j fs. source_nthOption fss j=SOME fs /\ ~(w=0) ==>
     source_fieldBounds S cval env phi rho w fs) ==>
   st_mem S(source_blockFibre S cval env phi w iw rho fss ess idx)(c_strictU(st_core S)w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `w=0` THENL
   [ASM_REWRITE_TAC[SOURCE_BLOCK_FIBRE;st_mem;c_strictU;c_tg] THEN
    MATCH_MP_TAC C_SUMSET_ZERO_MEM_PROP THEN ASM_REWRITE_TAC[GSYM SET_THEORY];
    ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE;st_mem;C_MEM_STRICTU_POS;GSYM SET_THEORY;
      C_STRICT_SUMSET] THEN
    SUBGOAL_THEN `c_mem(st_core S)
      (c_sumSet(st_core S)w(source_sumFibre S cval env phi w iw rho fss ess idx))(c_tyU(st_core S)w)` ASSUME_TAC THENL
     [MATCH_MP_TAC C_SUMSET_MEM_TYU THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN
      REWRITE_TAC[GSYM st_mem;GSYM st_univ;GSYM st_typeU] THEN
      X_GEN_TAC `j:num` THEN MATCH_MP_TAC SOURCE_SUM_FIBRE_TYPED THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL[`st_core S:V set_core`;`w:num`;
        `c_sumSet(st_core S)w(source_sumFibre S cval env phi w iw rho fss ess idx)`] C_MEM_TYU) THEN
      ASM_REWRITE_TAC[GSYM SET_THEORY] THEN MESON_TAC[]]]);;
let SOURCE_BLOCK_FIBRE_TYPED = prove
 (`!S cval env phi w iw rho fss ess idx. SetTheory S /\
   (!j fs. source_nthOption fss j=SOME fs /\ ~(w=0) ==>
     source_fieldBounds S cval env phi rho w fs) ==>
   st_mem S(source_blockFibre S cval env phi w iw rho fss ess idx)(st_typeU S w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[st_mem;st_typeU;st_univ] THEN MATCH_MP_TAC C_STRICTU_SUBSET_TYU THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem] THEN
  MATCH_MP_TAC SOURCE_BLOCK_FIBRE_STRICT THEN ASM_REWRITE_TAC[]);;
let source_ctor_levels_theorems = [
 "SOURCE_SUM_FIBRE_TYPED",SOURCE_SUM_FIBRE_TYPED;
 "SOURCE_BLOCK_FIBRE_STRICT",SOURCE_BLOCK_FIBRE_STRICT;
 "SOURCE_BLOCK_FIBRE_TYPED",SOURCE_BLOCK_FIBRE_TYPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR LEVELS VERIFIED] %s\n%!" name)source_ctor_levels_theorems;;
