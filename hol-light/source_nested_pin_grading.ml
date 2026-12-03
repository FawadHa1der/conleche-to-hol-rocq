(* Nested firing pins evaluate the actual generated major arguments at
   the runtime prefix values and the recursor's declared universe instance. *)
open Con_leche;;
open Source_inst_spine_grading;;
open Source_abstract_prefix_reading;;
open Source_crest_level_parameters;;
let SOURCE_NESTED_PIN_GRADED = prove
 (`!e rp ks us xs d S cval env phi rho.
   source_fvarRange e<=rp /\ source_bvarBound e=0 /\ source_exprParams ks e /\ LENGTH us=LENGTH ks /\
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
   [MATCH_MP_TAC SOURCE_CLOSE_EXPR_PARAMS THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]]);;
let source_nested_pin_grading_theorems=["SOURCE_NESTED_PIN_GRADED",SOURCE_NESTED_PIN_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PIN GRADING VERIFIED] %s\n%!" name)source_nested_pin_grading_theorems;;
