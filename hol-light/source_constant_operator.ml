(* The actual indexed constructor operator is constant when the field and
   return readings omit its varying holes. This law is independent of any
   candidate model typing or source-checker semantic assumption. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_family;;
open Source_ctor_operator;;
open Source_nonrecursive_fields;;
let SOURCE_AGREE_OFF_SYM = prove
 (`!p rho rho'. source_agreeOff p rho rho' ==> source_agreeOff p rho' rho`,
  REWRITE_TAC[SOURCE_AGREE_OFF] THEN MESON_TAC[]);;
let SOURCE_NO_HOLES_FIBRE_SUBSET = prove
 (`!S cval env phi p rho rho' w iw fss ess idx. SetTheory S /\ source_agreeOff p rho rho' /\
   (!j fs. source_nthOption fss j=SOME fs ==>
     source_teleNoHoles p fs /\ ALL(source_noHoles(source_afterHoles p fs))(source_getDefault ess j[])) ==>
   source_subsetV S(source_blockFibre S cval env phi w iw rho fss ess idx)
     (source_blockFibre S cval env phi w iw rho' fss ess idx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `source_agreeOff p:(num->V)->(num->V)->bool`;`w:num`;`iw:num`;
   `fss:(kexpr list)list`;`ess:(kexpr list)list`] SOURCE_BLOCK_FIBRE_MONO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`j:num`;`fs:kexpr list`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `source_teleNoHoles p fs /\ ALL(source_noHoles(source_afterHoles p fs))(source_getDefault ess j[])`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_TELE_NO_HOLES_MONO THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[SOURCE_AGREES_OFF];
      MATCH_MP_TAC SOURCE_ALL_NO_HOLES_CONST THEN EXISTS_TAC `source_afterHoles p fs` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SOURCE_AGREES_OFF_TELE THEN REWRITE_TAC[SOURCE_AGREES_OFF]];
    DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho':num->V`;`idx:V`]) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NO_HOLES_FIBRE_EQUAL = prove
 (`!S cval env phi p rho rho' w iw fss ess idx. SetTheory S /\ source_agreeOff p rho rho' /\
   (!j fs. source_nthOption fss j=SOME fs ==>
     source_teleNoHoles p fs /\ ALL(source_noHoles(source_afterHoles p fs))(source_getDefault ess j[])) ==>
   source_blockFibre S cval env phi w iw rho fss ess idx=
    source_blockFibre S cval env phi w iw rho' fss ess idx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ST_EXT THEN EXISTS_TAC `S:st_ops` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_subsetV S(source_blockFibre S cval env phi w iw rho fss ess idx)
    (source_blockFibre S cval env phi w iw rho' fss ess idx) /\
   source_subsetV S(source_blockFibre S cval env phi w iw rho' fss ess idx)
    (source_blockFibre S cval env phi w iw rho fss ess idx)` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_NO_HOLES_FIBRE_SUBSET THEN EXISTS_TAC `p:num->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_AGREE_OFF_SYM];
    REWRITE_TAC[SOURCE_SUBSET_V] THEN MESON_TAC[]]);;
let SOURCE_NO_HOLES_OPERATOR_CONSTANT = prove
 (`!S cval env phi w iws indices frame fields results p. SetTheory S /\
   (!x y. source_agreeOff p(frame x)(frame y)) /\
   (!m j fs. source_nthOption(fields m)j=SOME fs ==>
     source_teleNoHoles p fs /\ ALL(source_noHoles(source_afterHoles p fs))(source_getDefault(results m)j[])) ==>
   !x y m. source_ctorOperator S cval env phi w iws indices frame fields results x m=
     source_ctorOperator S cval env phi w iws indices frame fields results y m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_OPERATOR] THEN
  MATCH_MP_TAC C_FAMOF_CONGR THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NO_HOLES_FIBRE_EQUAL THEN EXISTS_TAC `p:num->bool` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;
let source_constant_operator_theorems = [
 "SOURCE_AGREE_OFF_SYM",SOURCE_AGREE_OFF_SYM;
 "SOURCE_NO_HOLES_FIBRE_SUBSET",SOURCE_NO_HOLES_FIBRE_SUBSET;
 "SOURCE_NO_HOLES_FIBRE_EQUAL",SOURCE_NO_HOLES_FIBRE_EQUAL;
 "SOURCE_NO_HOLES_OPERATOR_CONSTANT",SOURCE_NO_HOLES_OPERATOR_CONSTANT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONSTANT OPERATOR VERIFIED] %s\n%!" name)source_constant_operator_theorems;;
