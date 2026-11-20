(* The actual free-variable replacement reads arbitrary supplied images.
   Source and target frames may differ, while subsequently opened binders
   retain exactly the same values on both sides. *)
open Con_leche;;
open Source_nest_syntax;;
open Source_prefix_values;;
open Source_hole_satisfaction;;
open Source_crest_app_reading;;
let SOURCE_FREE_IMAGES = new_definition
 `source_freeImages S cval env phi f ds dt rho target <=> !i. i<ds ==>
   ?h. f i=SOME h /\ source_bvarBound h=0 /\
    interp S cval env(source_readAt dt h)phi target=rho(ds-1-i)`;;
let SOURCE_CONS_VALUES_AGREE_INSIDE = prove
 (`!xs:V list. !rho target i. i<LENGTH xs ==>
   source_consValues xs rho i=source_consValues xs target i`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH;SOURCE_CONS_VALUES] THEN DISCH_TAC THEN
  ASM_CASES_TAC `i<LENGTH(t:V list)` THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `i=LENGTH(t:V list)` SUBST_ALL_TAC THENL [ASM_MESON_TAC[LT];ALL_TAC] THEN
  MP_TAC(SPECL[`t:V list`;`vpush h(rho:num->V)`;`0`]SOURCE_CONS_VALUES_OUTER) THEN
  MP_TAC(SPECL[`t:V list`;`vpush h(target:num->V)`;`0`]SOURCE_CONS_VALUES_OUTER) THEN
  REWRITE_TAC[ADD_CLAUSES;vpush] THEN MESON_TAC[]);;
let SOURCE_CLOSE_PREFIX_READ = prove
 (`!h S cval env phi target d xs. source_bvarBound h=0 ==>
   interp S cval env(source_closeN d(LENGTH xs)h)phi(source_consValues xs target)=
   interp S cval env(source_readAt d h)phi target`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`h:kexpr`;`d:num`;`LENGTH(xs:V list)`]SOURCE_CLOSED_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTERP_LIFTN;SOURCE_SHIFT_CONS_VALUES;SOURCE_READ_AT]);;
let SOURCE_FREE_REPLACEMENT_READING = prove
 (`!e S cval env phi f ds dt rho target xs.
   source_fvarRange e<=ds /\ source_bvarBound e<=LENGTH xs /\
   source_freeImages S cval env phi f ds dt rho target ==>
   interp S cval env(source_closeN dt(LENGTH xs)(source_replaceFVars f e))phi(source_consValues xs target)=
   interp S cval env(source_closeN ds(LENGTH xs)e)phi(source_consValues xs rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp;
      LE_0;LE_SUC_LT] THEN MESON_TAC[SOURCE_CONS_VALUES_AGREE_INSIDE];
    MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;LE_0;LE_SUC_LT] THEN STRIP_TAC THEN
    UNDISCH_TAC `source_freeImages S cval env phi f ds dt rho target` THEN REWRITE_TAC[SOURCE_FREE_IMAGES] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:kexpr` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp;SOURCE_CONS_VALUES_OUTER;SOURCE_CLOSE_PREFIX_READ];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`b:kexpr`] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE] THEN STRIP_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp] THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`b:kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dom_ih")(LABEL_TAC "body_ih")) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE] THEN STRIP_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp] THEN
    SUBGOAL_THEN `interp S cval env(source_closeN dt(LENGTH xs)(source_replaceFVars f a))phi(source_consValues xs target)=
     interp S cval env(source_closeN ds(LENGTH xs)a)phi(source_consValues xs rho)` SUBST1_TAC THENL
     [USE_THEN "dom_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:V` THEN
    REWRITE_TAC[SOURCE_CLOSE_STACK_APPEND] THEN
    USE_THEN "body_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES];
    MAP_EVERY X_GEN_TAC[`a:kexpr`;`b:kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dom_ih")(LABEL_TAC "body_ih")) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE] THEN STRIP_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp] THEN
    SUBGOAL_THEN `interp S cval env(source_closeN dt(LENGTH xs)(source_replaceFVars f a))phi(source_consValues xs target)=
     interp S cval env(source_closeN ds(LENGTH xs)a)phi(source_consValues xs rho)` SUBST1_TAC THENL
     [USE_THEN "dom_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:V` THEN
    REWRITE_TAC[SOURCE_CLOSE_STACK_APPEND] THEN
    USE_THEN "body_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES];
    MAP_EVERY X_GEN_TAC[`ty:kexpr`;`a:kexpr`;`b:kexpr`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ty_ih")(CONJUNCTS_THEN2 (LABEL_TAC "dom_ih")(LABEL_TAC "body_ih"))) THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE] THEN STRIP_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp] THEN
    SUBGOAL_THEN `interp S cval env(source_closeN dt(LENGTH xs)(source_replaceFVars f a))phi(source_consValues xs target)=
     interp S cval env(source_closeN ds(LENGTH xs)a)phi(source_consValues xs rho)` SUBST1_TAC THENL
     [USE_THEN "dom_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN REWRITE_TAC[SOURCE_CLOSE_STACK_APPEND] THEN
    USE_THEN "body_ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES];
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND] THEN STRIP_TAC THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp] THEN ASM_MESON_TAC[]]);;
let SOURCE_FREE_REPLACEMENT_READ_AT = prove
 (`!e S cval env phi f ds dt rho target.
   source_fvarRange e<=ds /\ source_bvarBound e=0 /\ source_freeImages S cval env phi f ds dt rho target ==>
   interp S cval env(source_readAt dt(source_replaceFVars f e))phi target=
    interp S cval env(source_readAt ds e)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `f:num->kexpr option`;`ds:num`;`dt:num`;`rho:num->V`;`target:num->V`;`[]:V list`]SOURCE_FREE_REPLACEMENT_READING) THEN
  ASM_REWRITE_TAC[LENGTH;LE_REFL;SOURCE_CONS_VALUES;SOURCE_READ_AT]);;
let source_free_replacement_reading_theorems=[
 "SOURCE_CONS_VALUES_AGREE_INSIDE",SOURCE_CONS_VALUES_AGREE_INSIDE;
 "SOURCE_CLOSE_PREFIX_READ",SOURCE_CLOSE_PREFIX_READ;
 "SOURCE_FREE_REPLACEMENT_READING",SOURCE_FREE_REPLACEMENT_READING;
 "SOURCE_FREE_REPLACEMENT_READ_AT",SOURCE_FREE_REPLACEMENT_READ_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FREE REPLACEMENT READING VERIFIED] %s\n%!" name)source_free_replacement_reading_theorems;;
