(* Constructor returns read the intended hole family after the concrete
   field-value pushes. Its curried application is the indexed carrier at
   the actual tuple of result arguments. *)
open Con_leche;;
open Source_syntax;;
open Source_nat_reduction;;
open Source_hole_spines;;
open Source_hole_values;;
open Source_tuple_values;;
let SOURCE_CONS_VALUES_OUTER = prove
 (`!xs rho i. source_consValues xs rho(LENGTH xs+i)=rho i`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONS_VALUES;LENGTH;ADD_CLAUSES] THEN
    ONCE_REWRITE_TAC[GSYM ADD_SUC] THEN ASM_REWRITE_TAC[vpush]]);;
let SOURCE_RETURN_HEAD_READING = prove
 (`!S cval env phi d n body i ty xs rho.
   getAppFn body=EFVar i ty /\ i<d /\ LENGTH xs=n ==>
   interp S cval env(source_readAt(d+n)body)phi(source_consValues xs rho)=
    spine_apps S(rho(d-1-i))
      (MAP(\a. interp S cval env a phi(source_consValues xs rho))(MAP(source_readAt(d+n))(getAppArgs body)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt(d+n)body=
    mkAppN(source_readAt(d+n)(EFVar i ty))(MAP(source_readAt(d+n))(getAppArgs body))` SUBST1_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN ASM_REWRITE_TAC[SOURCE_READ_MKAPPN];ALL_TAC] THEN
  SUBGOAL_THEN `i<d+n /\ (d+n)-1-i=LENGTH(xs:V list)+(d-1-i)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_OFFSET_ADD] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LTE_TRANS;LE_ADD];REWRITE_TAC[ADD_SYM]];ALL_TAC] THEN
  ASM_REWRITE_TAC[SPINE_INTERP_APPS;SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES] THEN
  ASM_MESON_TAC[SOURCE_CONS_VALUES_OUTER]);;
let SOURCE_RETURN_MEMBER_READING = prove
 (`!S cval env phi d n body i ty xs rho params ids u X.
   SetTheory S /\ getAppFn body=EFVar i ty /\ i<d /\ LENGTH xs=n /\
   rho(d-1-i)=source_holeFamily S cval env phi params ids(\ys. st_app S X(source_tupW S u ys)) /\
   source_spineFit S cval env phi params ids
    (MAP(\a. interp S cval env a phi(source_consValues xs rho))(MAP(source_readAt(d+n))(getAppArgs body))) ==>
   interp S cval env(source_readAt(d+n)body)phi(source_consValues xs rho)=
    st_app S X(source_tupW S u
     (MAP(\a. interp S cval env a phi(source_consValues xs rho))(MAP(source_readAt(d+n))(getAppArgs body))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `d:num`;`n:num`;`body:kexpr`;`i:num`;`ty:kexpr`;`xs:V list`;`rho:num->V`] SOURCE_RETURN_HEAD_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SOURCE_HOLE_FAMILY_APP THEN ASM_REWRITE_TAC[]);;
let source_ctor_return_theorems = [
 "SOURCE_CONS_VALUES_OUTER",SOURCE_CONS_VALUES_OUTER;
 "SOURCE_RETURN_HEAD_READING",SOURCE_RETURN_HEAD_READING;
 "SOURCE_RETURN_MEMBER_READING",SOURCE_RETURN_MEMBER_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR RETURN VERIFIED] %s\n%!" name)source_ctor_return_theorems;;
