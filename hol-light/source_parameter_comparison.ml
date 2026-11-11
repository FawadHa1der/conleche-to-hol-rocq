(* Actual successful rows of domain comparisons transfer membership
   between the two independently annotated opened telescopes. *)
open Con_leche;;
open Source_block_telescope;;
open Source_hole_telescope;;
open Source_hole_spines;;
open Source_parameter_context_type;;
open Source_parameter_domain;;
let SOURCE_OPEN_PIS_SUC_RUN = prove
 (`!n e d vars tail. source_openPisAtFvars(SUC n)e d=SOME(vars,tail) <=>
   ?A B more. e=EForall A B /\ vars=CONS(EFVar d A)more /\
    source_openPisAtFvars n(source_inst1(EFVar d A)0 B)(SUC d)=SOME(more,tail)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "kexpr";injectivity "kexpr";distinctness "option";
    SOURCE_OPTION_MAP_SOME;PAIR_EQ;EXISTS_PAIR_THM;FST;SND] THEN MESON_TAC[]);;
let SOURCE_OPENED_PARAMETER_FIT = prove
 (`!n S cval env phi d a b av atail bv btail Gamma rho xs.
   SetTheory S /\ source_openPisAtFvars n a d=SOME(av,atail) /\ source_openPisAtFvars n b d=SOME(bv,btail) /\
   (!j x y. j<n /\ source_nthOption bv j=SOME x /\ source_nthOption av j=SOME y ==>
    source_defeqClaim S cval env phi(d+j)(source_fvarTypeD x)(source_fvarTypeD y)) /\
   source_contextType S cval env phi Gamma d a /\ source_contextType S cval env phi Gamma d b /\
   GSat S cval env Gamma phi rho ==>
   (source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD bv))xs <=>
    source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD av))xs)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_openPisAtFvars(SUC n)a d=SOME(av,atail)` THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `aa:kexpr list` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `source_openPisAtFvars(SUC n)b d=SOME(bv,btail)` THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:kexpr`(X_CHOOSE_THEN `E:kexpr`(X_CHOOSE_THEN `bb:kexpr list` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `a=EForall A B` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `b=EForall D E` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `av=CONS(EFVar d A)aa` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `bv=CONS(EFVar d D)bb` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `source_defeqClaim S cval env phi d D A` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`0`;`EFVar d D`;`EFVar d A`]) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_CONS;LT_SUC_LE;LE_0;ADD_CLAUSES;SOURCE_FVAR_TYPE];ALL_TAC] THEN
  SUBGOAL_THEN `!sigma. GSat S cval env Gamma phi sigma ==>
   interp S cval env(source_readAt d D)phi sigma=interp S cval env(source_readAt d A)phi sigma` ASSUME_TAC THENL
   [X_GEN_TAC `sigma:num->V` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_CONTEXT_DOMAIN_EQUAL THEN
    EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_CONTEXT_TYPE_DOMAIN];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d D)phi rho=interp S cval env(source_readAt d A)phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN
  MATCH_MP_TAC(TAUT `(q ==> (r <=> s)) ==> ((q /\ r) <=> (q /\ s))`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `GSat S cval env(CONS(source_readAt d A)Gamma)phi(vpush a0 rho)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSAT_CONS] THEN
    ASM_MESON_TAC[SOURCE_CONTEXT_TYPE;SOURCE_CONTEXT_TYPE_DOMAIN;SOURCE_GRADEDTY];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `SUC d`;`source_inst1(EFVar d A)0 B`;`source_inst1(EFVar d D)0 E`;
   `aa:kexpr list`;`atail:kexpr`;`bb:kexpr list`;`btail:kexpr`;`CONS(source_readAt d A)Gamma`;
   `vpush a0 rho`;`a1:V list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC[`j:num`;`x:kexpr`;`y:kexpr`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`SUC j`;`x:kexpr`;`y:kexpr`]) THEN
    ASM_REWRITE_TAC[LT_SUC;SOURCE_NTH_OPTION_CONS;NOT_SUC;SUC_SUB1;ADD_CLAUSES];
    MATCH_MP_TAC SOURCE_CONTEXT_TYPE_OPEN_EQUAL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CONTEXT_TYPE_OPEN_EQUAL THEN ASM_REWRITE_TAC[]]);;
let source_parameter_comparison_theorems = [
 "SOURCE_OPEN_PIS_SUC_RUN",SOURCE_OPEN_PIS_SUC_RUN;
 "SOURCE_OPENED_PARAMETER_FIT",SOURCE_OPENED_PARAMETER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PARAMETER COMPARISON VERIFIED] %s\n%!" name)source_parameter_comparison_theorems;;
