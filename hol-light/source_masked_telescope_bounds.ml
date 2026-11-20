(* Support bounds observe only a selected finite outer-frame mask and
   preceding ordinary fields. This makes out-of-scope frame values
   irrelevant before cached container bounds are transported. *)
open Con_leche;;
open Set_theory_core;;
open Source_recursive_telescope_bounds;;
let SOURCE_MASKED_TELESCOPE_AGREE = new_definition
 `source_maskedTelescopeAgree (mask:num->bool) (ord:num->bool) l (rho:num->V)rho' <=> !i.
   (i<l /\ ord(l-1-i) ==> rho i=rho' i) /\ (l<=i /\ mask(i-l) ==> rho i=rho' i)`;;
let SOURCE_MASKED_TELESCOPE_AGREE_REFL = prove
 (`!mask ord l rho. source_maskedTelescopeAgree mask ord l rho rho`,
  REWRITE_TAC[SOURCE_MASKED_TELESCOPE_AGREE]);;
let SOURCE_MASKED_TELESCOPE_AGREE_PUSH = prove
 (`!mask ord l rho rho' a. source_maskedTelescopeAgree mask ord l rho rho' ==>
   source_maskedTelescopeAgree mask ord(SUC l)(vpush a rho)(vpush a rho')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MASKED_TELESCOPE_AGREE] THEN DISCH_TAC THEN
  X_GEN_TAC `i:num` THEN STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[vpush;SUC_SUB1;SOURCE_SUB_ASSOC;ONE;LT_SUC;LE_SUC;SUB_SUC;CONJUNCT1 LE;NOT_SUC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[SOURCE_SUB_ASSOC;ONE;ADD_CLAUSES;SUB_SUC] THEN MESON_TAC[]);;
let SOURCE_MASKED_ORDINARY_READINGS = new_definition
 `source_maskedOrdinaryReadings S cval env phi mask ord l fs <=> !i f.
   source_nthOption fs i=SOME f /\ ord(l+i) ==> !rho rho'.
   source_maskedTelescopeAgree mask ord(l+i)rho rho' ==> interp S cval env f phi rho=interp S cval env f phi rho'`;;
let SOURCE_MASKED_ORDINARY_READINGS_HEAD = prove
 (`!S cval env phi mask ord l f fs rho rho'. source_maskedOrdinaryReadings S cval env phi mask ord l(CONS f fs) /\
   ord l /\ source_maskedTelescopeAgree mask ord l rho rho' ==> interp S cval env f phi rho=interp S cval env f phi rho'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MASKED_ORDINARY_READINGS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`f:kexpr`]) THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES;NOT_SUC;SUC_SUB1] THEN ASM_MESON_TAC[]);;
let SOURCE_MASKED_ORDINARY_READINGS_TAIL = prove
 (`!S cval env phi mask ord l f fs. source_maskedOrdinaryReadings S cval env phi mask ord l(CONS f fs) ==>
   source_maskedOrdinaryReadings S cval env phi mask ord(SUC l)fs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MASKED_ORDINARY_READINGS] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`g:kexpr`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`SUC i`;`g:kexpr`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES;NOT_SUC;SUC_SUB1]);;
let SOURCE_MASKED_TELESCOPE_BOUND_AGREE = prove
 (`!fs S cval env phi w mask ord af l rho rho'. SetTheory S /\
   (!n s s'. source_maskedTelescopeAgree mask ord n s s' ==> af n s=af n s') /\
   source_maskedOrdinaryReadings S cval env phi mask ord l fs /\ source_maskedTelescopeAgree mask ord l rho rho' ==>
   source_telescopeBound S cval env phi w ord af fs l rho=
   source_telescopeBound S cval env phi w ord af fs l rho'`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TELESCOPE_BOUND];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_TELESCOPE_BOUND] THEN
    SUBGOAL_THEN `(af:num->(num->V)->V)l rho=af l rho'` SUBST1_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN AP_TERM_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `interp S cval env h phi rho=interp S cval env h phi rho'` SUBST1_TAC THENL
       [ASM_MESON_TAC[SOURCE_MASKED_ORDINARY_READINGS_HEAD];ALL_TAC] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC C_IMAGE_CONGR THEN ASM_REWRITE_TAC[GSYM SET_THEORY] THEN
      X_GEN_TAC `a:V` THEN DISCH_TAC;
      ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `mask:num->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_MASKED_ORDINARY_READINGS_TAIL;SOURCE_MASKED_TELESCOPE_AGREE_PUSH]]);;
let source_masked_telescope_bounds_theorems=[
 "SOURCE_MASKED_TELESCOPE_AGREE_REFL",SOURCE_MASKED_TELESCOPE_AGREE_REFL;
 "SOURCE_MASKED_TELESCOPE_AGREE_PUSH",SOURCE_MASKED_TELESCOPE_AGREE_PUSH;
 "SOURCE_MASKED_ORDINARY_READINGS_HEAD",SOURCE_MASKED_ORDINARY_READINGS_HEAD;
 "SOURCE_MASKED_ORDINARY_READINGS_TAIL",SOURCE_MASKED_ORDINARY_READINGS_TAIL;
 "SOURCE_MASKED_TELESCOPE_BOUND_AGREE",SOURCE_MASKED_TELESCOPE_BOUND_AGREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MASKED TELESCOPE BOUNDS VERIFIED] %s\n%!" name)source_masked_telescope_bounds_theorems;;
