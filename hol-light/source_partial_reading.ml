(* Partial restoration leaves ordinary parameters unchanged and replaces
   temporary holes. The frame is computed from the actual images. *)
open Con_leche;;
open Source_free_replacement_reading;;
open Source_recursive_frame_shift;;
let SOURCE_PARTIAL_IMAGES = new_definition
 `source_partialImages S cval env phi f ds dt rho target <=> !i. i<ds ==>
   (match f i with NONE -> target(dt-1-i)=rho(ds-1-i)
    | SOME h -> source_bvarBound h=0 /\ interp S cval env(source_readAt dt h)phi target=rho(ds-1-i))`;;
let SOURCE_PARTIAL_IMAGE = new_definition
 `source_partialImage f i=match f i with SOME h -> h | NONE -> EFVar i(ESort LZero)`;;
let SOURCE_READBACK_FRAME = new_definition
 `source_readbackFrame S cval env phi f ds dt target=
   source_consValues(list_of_seq(\i. interp S cval env(source_readAt dt(source_partialImage f i))phi target)ds)
    (source_dropFrame dt target)`;;
let SOURCE_READBACK_FRAME_INDEX = prove
 (`!S cval env phi f ds dt target i. i<ds ==>
   source_readbackFrame S cval env phi f ds dt target(ds-1-i)=
    interp S cval env(source_readAt dt(source_partialImage f i))phi target`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_READBACK_FRAME] THEN
  ASM_SIMP_TAC[SOURCE_CONS_VALUES_SEQ]);;
let SOURCE_READBACK_PARTIAL_IMAGES = prove
 (`!S cval env phi f ds dt target.
   (!i h. i<ds /\ f i=SOME h ==> source_bvarBound h=0) ==>
   source_partialImages S cval env phi f ds dt(source_readbackFrame S cval env phi f ds dt target)target`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_PARTIAL_IMAGES] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_READBACK_FRAME_INDEX] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
     (ISPEC `(f:num->kexpr option)i`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_PARTIAL_IMAGE;SOURCE_READ_AT;SOURCE_CLOSEN;interp;ADD_CLAUSES] THEN
  ASM_MESON_TAC[]);;
let SOURCE_PARTIAL_REPLACEMENT_READING = prove
 (`!e S cval env phi f ds dt rho target xs.
   source_fvarRange e<=ds /\ source_bvarBound e<=LENGTH xs /\
   source_partialImages S cval env phi f ds dt rho target ==>
   interp S cval env(source_closeN dt(LENGTH xs)(source_replaceFVars f e))phi(source_consValues xs target)=
   interp S cval env(source_closeN ds(LENGTH xs)e)phi(source_consValues xs rho)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;SOURCE_REPLACE_FVARS;SOURCE_CLOSEN;interp;
      LE_0;LE_SUC_LT] THEN MESON_TAC[SOURCE_CONS_VALUES_AGREE_INSIDE];
    MAP_EVERY X_GEN_TAC[`i:num`;`ty:kexpr`] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;LE_0;LE_SUC_LT] THEN STRIP_TAC THEN
    UNDISCH_TAC `source_partialImages S cval env phi f ds dt rho target` THEN REWRITE_TAC[SOURCE_PARTIAL_IMAGES] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)
     (ISPEC `(f:num->kexpr option)i`(cases "option")) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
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
let SOURCE_PARTIAL_REPLACEMENT_READ_AT = prove
 (`!e S cval env phi f ds dt rho target.
   source_fvarRange e<=ds /\ source_bvarBound e=0 /\ source_partialImages S cval env phi f ds dt rho target ==>
   interp S cval env(source_readAt dt(source_replaceFVars f e))phi target=
    interp S cval env(source_readAt ds e)phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `f:num->kexpr option`;`ds:num`;`dt:num`;`rho:num->V`;`target:num->V`;`[]:V list`]SOURCE_PARTIAL_REPLACEMENT_READING) THEN
  ASM_REWRITE_TAC[LENGTH;LE_REFL;SOURCE_CONS_VALUES;SOURCE_READ_AT]);;
let source_partial_reading_theorems=[
 "SOURCE_READBACK_FRAME_INDEX",SOURCE_READBACK_FRAME_INDEX;
 "SOURCE_READBACK_PARTIAL_IMAGES",SOURCE_READBACK_PARTIAL_IMAGES;
 "SOURCE_PARTIAL_REPLACEMENT_READING",SOURCE_PARTIAL_REPLACEMENT_READING;
 "SOURCE_PARTIAL_REPLACEMENT_READ_AT",SOURCE_PARTIAL_REPLACEMENT_READ_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PARTIAL READING VERIFIED] %s\n%!" name)source_partial_reading_theorems;;
