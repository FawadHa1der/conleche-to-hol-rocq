(* Successful declaration witnesses may use a different natural fuel at
   each step. The relation contains only literal source executions. *)
open Con_leche;;
open Source_knot;;
open Source_full_dispatch;;
open Source_inference;;
open Source_lambda;;
let source_fueled_run_rules,source_fueled_run_induct,source_fueled_run_cases =
 new_inductive_definition
 `(!mode pins fe. source_fueledRun mode pins [] fe fe) /\
  (!mode pins decl ds fe mid out fuel.
   source_checkFullDecl(source_pureKnot mode fuel)pins fe decl=INR mid /\
   source_fueledRun mode pins ds mid out ==>
   source_fueledRun mode pins(CONS decl ds)fe out)`;;
let SOURCE_FUELED_RUN_NIL = prove
 (`!mode pins fe out. source_fueledRun mode pins [] fe out <=> out=fe`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[source_fueled_run_cases] THEN
  REWRITE_TAC[distinctness "list"] THEN MESON_TAC[]);;
let SOURCE_FUELED_RUN_CONS = prove
 (`!mode pins decl ds fe out. source_fueledRun mode pins(CONS decl ds)fe out <=>
   ?fuel mid. source_checkFullDecl(source_pureKnot mode fuel)pins fe decl=INR mid /\
    source_fueledRun mode pins ds mid out`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV[source_fueled_run_cases] THEN
  REWRITE_TAC[distinctness "list";injectivity "list"] THEN MESON_TAC[]);;
let SOURCE_FUELED_RUN_APPEND = prove
 (`!xs ys mode pins fe out. source_fueledRun mode pins(APPEND xs ys)fe out <=>
   ?mid. source_fueledRun mode pins xs fe mid /\ source_fueledRun mode pins ys mid out`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;SOURCE_FUELED_RUN_NIL;SOURCE_FUELED_RUN_CONS] THEN
  MESON_TAC[]);;
let SOURCE_FUELED_FIXED_FOLD = prove
 (`!ds mode fuel pins fe out.
   source_checkFullFold(source_pureKnot mode fuel)pins fe ds=INR out ==>
   source_fueledRun mode pins ds fe out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;injectivity "sum";SOURCE_FUELED_RUN_NIL] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS] THEN
    FIRST_X_ASSUM(fun ih ->
      DISCH_THEN(CHOOSE_THEN(fun h ->
        ACCEPT_TAC(MATCH_MP (CONJUNCT2 source_fueled_run_rules)
          (CONJ (CONJUNCT1 h) (MATCH_MP ih (CONJUNCT2 h)))))))]);;
let SOURCE_FUELED_RUN_STEP = prove
 (`!mode pins fe decl out. (?fuel. source_checkFullDecl(source_pureKnot mode fuel)pins fe decl=INR out) ==>
   source_fueledRun mode pins [decl] fe out`,
  REWRITE_TAC[SOURCE_FUELED_RUN_CONS;SOURCE_FUELED_RUN_NIL] THEN MESON_TAC[]);;
let source_fueled_run_theorems=[
 "SOURCE_FUELED_RUN_NIL",SOURCE_FUELED_RUN_NIL;
 "SOURCE_FUELED_RUN_CONS",SOURCE_FUELED_RUN_CONS;
 "SOURCE_FUELED_RUN_APPEND",SOURCE_FUELED_RUN_APPEND;
 "SOURCE_FUELED_FIXED_FOLD",SOURCE_FUELED_FIXED_FOLD;
 "SOURCE_FUELED_RUN_STEP",SOURCE_FUELED_RUN_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED RUN VERIFIED] %s\n%!" name)source_fueled_run_theorems;;
