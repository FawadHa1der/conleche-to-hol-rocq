(* The dependent-function support bound is small on every valuation.
   Its dependence follows the retained normalized output, including
   parameter slots needed by annotations. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_theory_family;;
open Set_model_ops;;
open Source_nested_bound_invariant;;
open Source_recursive_products;;
open Source_hole_telescope;;
open Source_hole_closing;;
open Source_recursive_field_agreement;;
let SOURCE_NO_HOLES_UNION = prove
 (`!e d p q. source_noHoles p(source_readAt d e) /\ source_noHoles q(source_readAt d e) ==>
   source_noHoles(\i. p i \/ q i)(source_readAt d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_UNUSED_READING THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_NO_HOLES_LOOSE]);;
let SOURCE_PI_BOUND_SMALL_ALL = prove
 (`!S cval env phi w A B. SetTheory S /\ (!rho. source_smallAt S w(B rho)) ==>
   !rho. source_smallAt S w(source_piBound S cval env phi w A B rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC[SOURCE_PI_BOUND] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[SOURCE_SMALL_AT] THEN DISCH_TAC THEN REWRITE_TAC[st_mem;st_tg] THEN
    MATCH_MP_TAC C_TG_SIGMA_PAIRS_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY;GSYM st_mem;GSYM st_tg] THEN
    ASM_SIMP_TAC[st_tg;C_TG_POS;GSYM SET_THEORY] THEN ASM_MESON_TAC[SOURCE_SMALL_AT;st_tg];
    REWRITE_TAC[SOURCE_SMALL_AT] THEN
    ASM_SIMP_TAC[ST_EMPTY_CORE;st_mem;st_tg;C_EMPTY_MEM_TG;GSYM SET_THEORY]]);;
let SOURCE_PARAMETER_AGREEMENT_PUSH = prove
 (`!d np rho rho' x.
   (!i. d-np<=i /\ i<d ==> (rho:num->V)i=rho' i) ==>
   !i. SUC d-np<=i /\ i<SUC d ==> vpush x rho i=vpush x rho' i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[vpush];
    REWRITE_TAC[vpush;GSYM SOURCE_PRE_LE;SUB_PRESUC;LT_SUC] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_NESTED_BOUND_INVARIANT_PI = prove
 (`!S cval env phi w ctx prog d A b nb B.
   SetTheory S /\ source_hiAt ctx(LENGTH(prog:source_nest_hole list))<=d /\
   source_frame d A /\
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))A /\
   source_closeN d 1 b=source_readAt(SUC d)nb /\
   source_nestedBoundInvariant ctx prog(SUC d)nb B ==>
   source_nestedBoundInvariant ctx prog d(EForall A b)
    (source_piBound S cval env phi w(source_readAt d A)B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_NESTED_BOUND_INVARIANT] THEN
  X_GEN_TAC `ignored:num->bool` THEN
  REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_NO_HOLES;ONE] THEN
  REWRITE_TAC[GSYM SOURCE_READ_AT;GSYM ONE] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d A)phi rho=interp S cval env(source_readAt d A)phi rho'` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NO_HOLES_READING THEN
    EXISTS_TAC `\i. source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))i \/ ignored i` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NO_HOLES_UNION THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC SOURCE_READ_NO_HOLES THEN EXISTS_TAC `source_ctxNames ctx` THEN
    ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_PI_BOUND] THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C_SIGMA_PAIRS_CONGR THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  UNDISCH_TAC `source_nestedBoundInvariant ctx prog(SUC d)nb (B:(num->V)->V)` THEN
  REWRITE_TAC[SOURCE_NESTED_BOUND_INVARIANT] THEN
  DISCH_THEN(MP_TAC o SPEC `source_shiftHole ignored`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL[`vpush x rho`;`vpush x rho'`]) THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_PARAMETER_AGREEMENT_PUSH THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SOURCE_CLOSED_HOLES_SHIFT] THEN
      UNDISCH_TAC `source_agreeOff(\i. source_closedHoles d(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))i \/ ignored i)rho rho'` THEN
      REWRITE_TAC[SOURCE_AGREE_OFF] THEN DISCH_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[SOURCE_SHIFT_HOLE;vpush]];
    REWRITE_TAC[]]);;
let SOURCE_NESTED_BOUND_READING = prove
 (`!ctx prog d nf nf' B. source_readAt d nf=source_readAt d nf' ==>
   (source_nestedBoundInvariant ctx prog d nf B <=> source_nestedBoundInvariant ctx prog d nf' B)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_NESTED_BOUND_INVARIANT] THEN ASM_REWRITE_TAC[]);;
let source_nested_pi_bound_theorems=[
 "SOURCE_NESTED_BOUND_READING",SOURCE_NESTED_BOUND_READING;
 "SOURCE_NO_HOLES_UNION",SOURCE_NO_HOLES_UNION;
 "SOURCE_PI_BOUND_SMALL_ALL",SOURCE_PI_BOUND_SMALL_ALL;
 "SOURCE_PARAMETER_AGREEMENT_PUSH",SOURCE_PARAMETER_AGREEMENT_PUSH;
 "SOURCE_NESTED_BOUND_INVARIANT_PI",SOURCE_NESTED_BOUND_INVARIANT_PI];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PI BOUND VERIFIED] %s\n%!" name)source_nested_pi_bound_theorems;;
