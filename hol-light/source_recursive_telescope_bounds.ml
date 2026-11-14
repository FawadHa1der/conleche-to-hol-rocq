(* The uniform telescope bound follows TeleAcc: ordinary fields are
   quantified over their guarded domains; recursive fields use an empty
   placeholder.  The latter is justified only by ordinary-slot agreement. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_universe;;
open Set_model_ops;;
open Source_recursive_bounds;;
let SOURCE_TELESCOPE_AGREE = new_definition
 `source_telescopeAgree k (ord:num->bool) l (rho:num->V) rho' <=> !i.
   (i<l /\ ord(l-1-i) ==> rho i=rho' i) /\ (l+k<=i ==> rho i=rho' i)`;;
let SOURCE_TELESCOPE_AGREE_REFL = prove
 (`!k ord l rho. source_telescopeAgree k ord l rho rho`,
  REWRITE_TAC[SOURCE_TELESCOPE_AGREE]);;
let SOURCE_TELESCOPE_AGREE_PUSH = prove
 (`!k ord l rho rho' a. source_telescopeAgree k ord l rho rho' ==>
   source_telescopeAgree k ord(SUC l)(vpush a rho)(vpush a rho')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TELESCOPE_AGREE] THEN DISCH_TAC THEN
  X_GEN_TAC `i:num` THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[vpush;SUC_SUB1;SOURCE_SUB_ASSOC;ONE;LT_SUC;ADD_CLAUSES;LE_SUC] THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[SOURCE_SUB_ASSOC;ONE;ADD_CLAUSES;SUB_SUC] THEN MESON_TAC[]);;
let SOURCE_TELESCOPE_AGREE_PUSH_RECURSIVE = prove
 (`!k ord l rho rho' a b. source_telescopeAgree k ord l rho rho' /\ ~ord l ==>
   source_telescopeAgree k ord(SUC l)(vpush a rho)(vpush b rho')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TELESCOPE_AGREE] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  ASM_REWRITE_TAC[vpush;SUC_SUB1;SOURCE_SUB_ASSOC;SUB_0;ONE;LT_SUC;ADD_CLAUSES;LE_SUC;CONJUNCT1 LE;NOT_SUC;SUB_SUC] THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[SOURCE_SUB_ASSOC;ONE;ADD_CLAUSES;SUB_SUC] THEN MESON_TAC[]);;
let SOURCE_ORDINARY_READINGS = new_definition
 `source_ordinaryReadings S cval env phi k ord l fs <=> !i f.
   source_nthOption fs i=SOME f /\ ord(l+i) ==> !rho rho'.
   source_telescopeAgree k ord(l+i)rho rho' ==> interp S cval env f phi rho=interp S cval env f phi rho'`;;
let SOURCE_ORDINARY_READINGS_HEAD = prove
 (`!S cval env phi k ord l f fs rho rho'. source_ordinaryReadings S cval env phi k ord l(CONS f fs) /\
   ord l /\ source_telescopeAgree k ord l rho rho' ==> interp S cval env f phi rho=interp S cval env f phi rho'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORDINARY_READINGS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`f:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES;NOT_SUC;SUC_SUB1] THEN ASM_MESON_TAC[]);;
let SOURCE_ORDINARY_READINGS_TAIL = prove
 (`!S cval env phi k ord l f fs. source_ordinaryReadings S cval env phi k ord l(CONS f fs) ==>
   source_ordinaryReadings S cval env phi k ord(SUC l)fs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORDINARY_READINGS] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`g:kexpr`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`SUC i`;`g:kexpr`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES;NOT_SUC;SUC_SUB1]);;
let SOURCE_TELESCOPE_BOUND = new_recursive_definition list_RECURSION
 `(!S cval env phi w ord af l rho. source_telescopeBound S cval env phi w ord af [] l rho=st_empty S) /\
  (!S cval env phi w ord af f fs l rho. source_telescopeBound S cval env phi w ord af(CONS f fs)l rho=
    source_supportSum S(source_guardBound S w(af l rho))
     (if ord l then c_union(st_core S)(c_image(st_core S)
       (\a. source_telescopeBound S cval env phi w ord af fs(SUC l)(vpush a rho))
       (source_guardBound S w(interp S cval env f phi rho)))
      else source_telescopeBound S cval env phi w ord af fs(SUC l)(vpush(st_empty S)rho)))`;;
let SOURCE_TELESCOPE_BOUND_SMALL = prove
 (`!fs S cval env phi w ord af l rho. SetTheory S ==>
   source_smallAt S w(source_telescopeBound S cval env phi w ord af fs l rho)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TELESCOPE_BOUND] THENL
   [ASM_SIMP_TAC[SOURCE_SMALL_AT;st_mem;st_tg;ST_EMPTY_CORE;C_EMPTY_MEM_TG;GSYM SET_THEORY];
    MATCH_MP_TAC SOURCE_SUPPORT_SUM_SMALL THEN ASM_SIMP_TAC[SOURCE_GUARD_BOUND_SMALL] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[SOURCE_SMALL_AT] THEN DISCH_TAC THEN
    REWRITE_TAC[st_mem] THEN MATCH_MP_TAC C_TG_UNION_MEM THEN
    ASM_SIMP_TAC[GSYM SET_THEORY;st_tg;C_TG_POS] THEN
    MATCH_MP_TAC C_TG_IMAGE_MEM THEN ASM_SIMP_TAC[GSYM SET_THEORY;C_TG_POS] THEN CONJ_TAC THENL
     [MP_TAC(SPECL[`S:st_ops`;`w:num`;`interp S cval env h phi rho`] SOURCE_GUARD_BOUND_SMALL) THEN
      ASM_SIMP_TAC[SOURCE_SMALL_AT;st_mem;st_tg];
      X_GEN_TAC `a:V` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
       `w:num`;`ord:num->bool`;`af:num->(num->V)->V`;`SUC l`;`vpush a rho`]) THEN
      ASM_SIMP_TAC[SOURCE_SMALL_AT;st_mem;st_tg]]]);;
let SOURCE_TELESCOPE_BOUND_AGREE = prove
 (`!fs S cval env phi w k ord af l rho rho'. SetTheory S /\
   (!n s s'. source_telescopeAgree k ord n s s' ==> af n s=af n s') /\
   source_ordinaryReadings S cval env phi k ord l fs /\ source_telescopeAgree k ord l rho rho' ==>
   source_telescopeBound S cval env phi w ord af fs l rho=
   source_telescopeBound S cval env phi w ord af fs l rho'`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TELESCOPE_BOUND];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_TELESCOPE_BOUND] THEN
    SUBGOAL_THEN `(af:num->(num->V)->V)l rho=af l rho'` SUBST1_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN AP_TERM_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `interp S cval env h phi rho=interp S cval env h phi rho'` SUBST1_TAC THENL
       [ASM_MESON_TAC[SOURCE_ORDINARY_READINGS_HEAD];ALL_TAC] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC C_IMAGE_CONGR THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN
      X_GEN_TAC `a:V` THEN DISCH_TAC;
      ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_ORDINARY_READINGS_TAIL;SOURCE_TELESCOPE_AGREE_PUSH]]);;
let source_recursive_telescope_bounds_theorems = [
 "SOURCE_TELESCOPE_AGREE_REFL",SOURCE_TELESCOPE_AGREE_REFL;
 "SOURCE_TELESCOPE_AGREE_PUSH",SOURCE_TELESCOPE_AGREE_PUSH;
 "SOURCE_TELESCOPE_AGREE_PUSH_RECURSIVE",SOURCE_TELESCOPE_AGREE_PUSH_RECURSIVE;
 "SOURCE_ORDINARY_READINGS_HEAD",SOURCE_ORDINARY_READINGS_HEAD;
 "SOURCE_ORDINARY_READINGS_TAIL",SOURCE_ORDINARY_READINGS_TAIL;
 "SOURCE_TELESCOPE_BOUND_SMALL",SOURCE_TELESCOPE_BOUND_SMALL;
 "SOURCE_TELESCOPE_BOUND_AGREE",SOURCE_TELESCOPE_BOUND_AGREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE TELESCOPE BOUNDS VERIFIED] %s\n%!" name)source_recursive_telescope_bounds_theorems;;
