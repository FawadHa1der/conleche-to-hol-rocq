(* Parameter-group accessibility, support assembly. The bound is the
   actual accPaths set already constructed from the primitive set model.
   Source: SetModel/Access.lean, ParamGroup.lfpP_acc_group. *)
open Set_theory_core;;
open Set_theory_types;;
open Set_theory_family;;
open Set_theory_sigma;;
open Set_theory_tuple;;
open Set_model_access;;
let c_parameterSupport = new_definition
 `c_parameterSupport (C:A set_core) bound (hasp:P->O->bool) rp valid p target <=>
   ?b g:A->O. c_subset C b(c_accPaths C bound) /\
    (!j. c_mem C j b ==> hasp p(g j)) /\
    (!p'. rp p p' /\ valid p' /\ (!j. c_mem C j b ==> hasp p'(g j)) ==> target p')`;;
let C_PARAMETER_SUPPORT_SINGLE = prove
 (`!C bound hasp rp valid p target ob.
   SetTheoryCore(C:A set_core) /\ (hasp:P->O->bool)p ob /\
   (!p'. rp p p' /\ valid p' /\ hasp p' ob ==> target p') ==>
   c_parameterSupport C bound hasp rp valid p target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_parameterSupport] THEN
  MAP_EVERY EXISTS_TAC[`c_unit(C:A set_core)`;`\j:A. ob:O`] THEN
  ASM_SIMP_TAC[c_subset;c_unit;C_MEM_SING] THEN
  ASM_MESON_TAC[C_PT_MEM_ACCPATHS]);;
let C_PARAMETER_SUPPORT_ASSEMBLE = prove
 (`!C bound hasp rp valid p target b0 bf gf keep.
   SetTheoryCore(C:A set_core) /\ c_subset C b0 bound /\
   (!j. c_mem C j b0 ==>
     c_subset C(bf j)(c_accPaths C bound) /\
     (!q. c_mem C q(bf(j:A)) ==> (hasp:P->O->bool)p(gf j q)) /\
     (!p'. rp p p' /\ valid p' /\
       (!q. c_mem C q(bf(j:A)) ==> hasp p'(gf j q)) ==> keep j p')) /\
   (!p'. rp p p' /\ valid p' /\ (!j. c_mem C j b0 ==> keep j p') ==> target p') ==>
   c_parameterSupport C bound hasp rp valid p target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c_parameterSupport] THEN
  MAP_EVERY EXISTS_TAC[`c_sigmaPairs(C:A set_core)b0 bf`;
    `\q:A. (gf:A->A->O)(c_sfst C q)(c_ssnd C q)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[c_subset] THEN X_GEN_TAC `q:A` THEN
    ASM_SIMP_TAC[C_MEM_SIGMA_PAIRS] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:A`(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC C_KPAIR_MEM_ACCPATHS THEN
    ASM_MESON_TAC[c_subset];
    X_GEN_TAC `q:A` THEN ASM_SIMP_TAC[C_MEM_SIGMA_PAIRS] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:A`(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[C_SFST_KPAIR;C_SSND_KPAIR] THEN ASM_MESON_TAC[];
    X_GEN_TAC `p':P` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!j:A. c_mem C j b0 ==> keep j(p':P)` ASSUME_TAC THENL
     [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `!q:A. c_mem C q(bf(j:A)) ==> (hasp:P->O->bool)p'(gf j q)` ASSUME_TAC THENL
       [X_GEN_TAC `q:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `c_mem(C:A set_core)(c_kpair C j q)(c_sigmaPairs C b0 bf)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[C_MEM_SIGMA_PAIRS] THEN MAP_EVERY EXISTS_TAC[`j:A`;`q:A`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
        UNDISCH_TAC `!j:A. c_mem C j(c_sigmaPairs C b0 bf) ==>
          (hasp:P->O->bool)p'((\q. gf(c_sfst C q)(c_ssnd C q))j)` THEN
        DISCH_THEN(MP_TAC o SPEC `c_kpair(C:A set_core)j q`) THEN
        ASM_SIMP_TAC[C_SFST_KPAIR;C_SSND_KPAIR];
        ASM_MESON_TAC[]];
      ASM_MESON_TAC[]]]);;
let C_PARAMETER_SUPPORT_COMPOSE = prove
 (`!C bound hasp rp valid p target b0 keep.
   SetTheoryCore(C:A set_core) /\ c_subset C b0 bound /\
   (!j. c_mem C j b0 ==> c_parameterSupport C bound(hasp:P->O->bool)rp valid p(keep j)) /\
   (!p'. rp p p' /\ valid p' /\ (!j. c_mem C j b0 ==> keep j p') ==> target p') ==>
   c_parameterSupport C bound hasp rp valid p target`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?bf:A->A. ?gf:A->A->O. !j. c_mem C j b0 ==>
    c_subset C(bf j)(c_accPaths C bound) /\
    (!q. c_mem C q(bf(j:A)) ==> (hasp:P->O->bool)p(gf j q)) /\
    (!p'. rp p p' /\ valid p' /\ (!q. c_mem C q(bf(j:A)) ==> hasp p'(gf j q)) ==> keep j p')`
    (X_CHOOSE_THEN `bf:A->A`(X_CHOOSE_THEN `gf:A->A->O` ASSUME_TAC)) THENL
   [UNDISCH_TAC `!j:A. c_mem C j b0 ==> c_parameterSupport C bound(hasp:P->O->bool)rp valid p(keep j)` THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o REWRITE_RULE[c_parameterSupport;RIGHT_IMP_EXISTS_THM;SKOLEM_THM]);ALL_TAC] THEN
  MATCH_MP_TAC C_PARAMETER_SUPPORT_ASSEMBLE THEN
  MAP_EVERY EXISTS_TAC[`b0:A`;`bf:A->A`;`gf:A->A->O`;`keep:A->P->bool`] THEN
  ASM_REWRITE_TAC[]);;
let set_model_param_support_theorems=[
 "C_PARAMETER_SUPPORT_SINGLE",C_PARAMETER_SUPPORT_SINGLE;
 "C_PARAMETER_SUPPORT_ASSEMBLE",C_PARAMETER_SUPPORT_ASSEMBLE;
 "C_PARAMETER_SUPPORT_COMPOSE",C_PARAMETER_SUPPORT_COMPOSE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[PARAMETER SUPPORT VERIFIED] %s\n%!" name)set_model_param_support_theorems;;
