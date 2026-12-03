(* Exact pin readings need universe support only after annotation erasure,
   which is supplied by the executed generated declaration check. *)
open Con_leche;;
open Source_nested_pin_reading;;
open Source_nested_pin_grading;;
open Source_reading_level_support;;
let SOURCE_SCOPED_PIN_READING = prove
 (`!e rp ks us xs d S cval env phi rho.
   source_fvarRange e<=rp /\ source_bvarBound e=0 /\ source_exprParams ks(source_readAt 0 e) /\ LENGTH us=LENGTH ks /\
   LENGTH xs=rp /\ ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)xs ==>
   interp S cval env(source_readAt d(source_instSpine xs(rp-1)
     (source_instantiateLevels ks us(source_abstractPrefix rp 0 e))))phi rho=
   interp S cval env(source_readAt rp e)(Level_substFn phi ks us)
    (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)xs)rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_abstractPrefix rp 0 e)=0 /\
    source_bvarBound(source_abstractPrefix rp 0 e)<=rp` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`rp:num`;`0`;`e:kexpr`]SOURCE_ABSTRACT_PREFIX_SCOPE) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;LE_REFL];ALL_TAC] THEN
  MP_TAC(SPECL[`xs:kexpr list`;`source_instantiateLevels ks us(source_abstractPrefix rp 0 e)`;`d:num`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
    SOURCE_INST_SPINE_READING) THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SOURCE_CLOSE_NO_FVARS;SOURCE_LEVELS_RANGE;SOURCE_ABSTRACT_PREFIX_READING] THEN
  REWRITE_TAC[SOURCE_READ_AT] THEN
  MATCH_MP_TAC SOURCE_INTERP_LEVELS THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`e:kexpr`;`ks:kname list`;`rp:num`;`0`;`0`;`0`]SOURCE_PARAMS_READING_DEPTH) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_READ_AT];ASM_REWRITE_TAC[]]);;
let SOURCE_SCOPED_PIN_GRADED = prove
 (`!e rp ks us xs d S cval env phi rho.
   source_fvarRange e<=rp /\ source_bvarBound e=0 /\ source_exprParams ks(source_readAt 0 e) /\ LENGTH us=LENGTH ks /\
   LENGTH xs=rp /\ ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)xs /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)xs ==>
   (GradedDenoted S cval env(source_readAt d(source_instSpine xs(rp-1)
     (source_instantiateLevels ks us(source_abstractPrefix rp 0 e))))phi rho <=>
   GradedDenoted S cval env(source_readAt rp e)(Level_substFn phi ks us)
    (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)xs)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_abstractPrefix rp 0 e)=0 /\
    source_bvarBound(source_abstractPrefix rp 0 e)<=rp` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`rp:num`;`0`;`e:kexpr`]SOURCE_ABSTRACT_PREFIX_SCOPE) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;LE_REFL];ALL_TAC] THEN
  MP_TAC(SPECL[`xs:kexpr list`;`source_instantiateLevels ks us(source_abstractPrefix rp 0 e)`;`d:num`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
    SOURCE_INST_SPINE_GRADED) THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LE_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SOURCE_CLOSE_NO_FVARS;SOURCE_LEVELS_RANGE;SOURCE_ABSTRACT_PREFIX_READING] THEN
  REWRITE_TAC[SOURCE_READ_AT] THEN
  MATCH_MP_TAC SOURCE_GRADED_LEVELS THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`e:kexpr`;`ks:kname list`;`rp:num`;`0`;`0`;`0`]SOURCE_PARAMS_READING_DEPTH) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_READ_AT];ASM_REWRITE_TAC[]]);;
let source_scoped_pin_reading_theorems=["SOURCE_SCOPED_PIN_READING",SOURCE_SCOPED_PIN_READING;
 "SOURCE_SCOPED_PIN_GRADED",SOURCE_SCOPED_PIN_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SCOPED PIN READING VERIFIED] %s\n%!" name)source_scoped_pin_reading_theorems;;
