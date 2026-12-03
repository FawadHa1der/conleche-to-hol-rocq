(* Concrete iota residual/index and nested-pin inputs. The residual uses
   ExprOpsC's bulk accumulator and one empty-accumulator bvar re-entry;
   its equality to the original chained residual is derived. *)
open Con_leche;;
open Plain_rule;;
open Source_inference;;
open Source_frame;;
open Source_iota;;
open Source_list_inst;;
open Source_bulk_instantiation;;
open Source_shift_iota_lists;;
open Source_nat_reduction;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_comparison_lists;;
open Source_fuel_run_composition;;
let SOURCE_BULK_RESIDUAL_HEAD = new_definition
 `source_bulkResidualHead tail arg term=match term with
   EForall dom body->tail body[arg] | _->NONE`;;
let SOURCE_BULK_PI_RESIDUAL = new_recursive_definition list_RECURSION
 `(!term acc.source_bulkPiResidual [] term acc=SOME(source_instantiateList acc term 0)) /\
  (!arg rest term acc.source_bulkPiResidual(CONS arg rest)term acc=match term with
    EForall dom body->source_bulkPiResidual rest body(CONS arg acc)
   | EBVar i->if acc=[] then NONE else
      source_bulkResidualHead(\body vs.source_bulkPiResidual rest body vs)arg
       (source_instantiateList acc term 0)
   | _->NONE)`;;
let SOURCE_CACHED_PI_RESIDUAL = new_definition
 `source_cachedPiResidual term args=source_cachedPure(source_bulkPiResidual args term [])`;;
let SOURCE_CACHED_IOTA_INDEX = new_definition
 `source_cachedIotaIndex r d mI rP cnP ty margs idx=
   if mI=rP then source_cachedPure T else
    source_cachedBind(source_cachedPiResidual ty margs)(\residual.
     match residual with NONE->source_cachedPure F | SOME result->
      source_cachedDefeqList(rule_drop cnP(getAppArgs result))r d idx)`;;
let SOURCE_BULK_PIN_SPINE = new_definition
 `source_bulkPinSpine args cursor term=if LENGTH args=cursor+1 then
   source_instantiateList(REVERSE args)term 0 else source_instSpine args cursor term`;;
let SOURCE_CACHED_PIN_ARGS = new_recursive_definition list_RECURSION
 `(!lps us args cursor.source_cachedPinArgs [] lps us args cursor=source_cachedPure []) /\
  (!pin rest lps us args cursor.source_cachedPinArgs(CONS pin rest)lps us args cursor=
    source_cachedBind(source_cachedPure(source_instantiateLevels lps us pin))(\leveled.
     source_cachedBind(source_cachedPure(source_bulkPinSpine args cursor leveled))(\opened.
      source_cachedBind(source_cachedPinArgs rest lps us args cursor)(\tail.
       source_cachedPure(CONS opened tail)))))`;;
let SOURCE_BULK_RESIDUAL_EMPTY_HEAD = prove
 (`!arg rest term.source_bulkPiResidual(CONS arg rest)term []=
   source_bulkResidualHead(\body vs.source_bulkPiResidual rest body vs)arg term`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `term:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL;SOURCE_BULK_RESIDUAL_HEAD]);;
let SOURCE_BULK_RESIDUAL_BVAR_REENTRY = prove
 (`!arg rest i v acc.source_bulkPiResidual(CONS arg rest)(EBVar i)(CONS v acc)=
   source_bulkPiResidual(CONS arg rest)(source_instantiateList(CONS v acc)(EBVar i)0)[]`,
  REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL;NOT_CONS_NIL;SOURCE_BULK_RESIDUAL_EMPTY_HEAD]);;
let SOURCE_BULK_PI_RESIDUAL_CHAINED = prove
 (`!args term acc.source_bulkPiResidual args term acc=
   source_piResidual args(source_instantiateList acc term 0)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL;SOURCE_PI_RESIDUAL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `?i.term=EBVar i` THENL
   [UNDISCH_TAC `?i.term=EBVar i` THEN DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
    ASM_CASES_TAC `acc:kexpr list=[]` THENL
     [ASM_REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL;SOURCE_PI_RESIDUAL;SOURCE_INSTANTIATE_LIST_NIL];
      ASM_REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL] THEN
      STRUCT_CASES_TAC(ISPEC `source_instantiateList acc(EBVar i)0`(cases "kexpr")) THEN
      ASM_REWRITE_TAC[SOURCE_BULK_RESIDUAL_HEAD;SOURCE_PI_RESIDUAL] THEN
      ASM_MESON_TAC[SOURCE_INSTANTIATE_LIST_SINGLE]];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `term:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_BULK_PI_RESIDUAL;SOURCE_INSTANTIATE_LIST_FVAR;SOURCE_INSTANTIATE_LIST_APP;
    SOURCE_INSTANTIATE_LIST_LAM;SOURCE_INSTANTIATE_LIST_SORT;SOURCE_INSTANTIATE_LIST_CONST;
    SOURCE_INSTANTIATE_LIST_PI;SOURCE_INSTANTIATE_LIST_LET;SOURCE_INSTANTIATE_LIST_LIT;
    SOURCE_INSTANTIATE_LIST_PROJ;SOURCE_PI_RESIDUAL] THEN
  ASM_MESON_TAC[SOURCE_INSTANTIATE_LIST_CONS;ONE]);;
let SOURCE_CACHED_PI_RESIDUAL_EXACT = prove
 (`!term args.source_cachedPiResidual term args=source_cachedPure(source_piResidual args term)`,
  REWRITE_TAC[SOURCE_CACHED_PI_RESIDUAL;SOURCE_BULK_PI_RESIDUAL_CHAINED;SOURCE_INSTANTIATE_LIST_NIL]);;
let SOURCE_INSTANTIATE_LIST_SNOC = prove
 (`!vs e a d.source_instantiateList(APPEND vs[a])e d=
   source_instantiateList vs(source_inst1 a(d+LENGTH vs)e)d`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;LENGTH;SOURCE_INSTANTIATE_LIST_NIL;
   SOURCE_INSTANTIATE_LIST_SINGLE;SOURCE_INSTANTIATE_LIST_CONS;ADD_CLAUSES;ADD_SUC]);;
let SOURCE_INST_SPINE_REVERSED_BULK = prove
 (`!args term.source_instSpine args(LENGTH args-1)term=
   source_instantiateList(REVERSE args)term 0`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INST_SPINE;LENGTH;REVERSE;SOURCE_INSTANTIATE_LIST_NIL;
   SUC_SUB1;SOURCE_INSTANTIATE_LIST_SNOC;LENGTH_REVERSE;ADD_CLAUSES]);;
let SOURCE_BULK_PIN_SPINE_EXACT = prove
 (`!args cursor term.source_bulkPinSpine args cursor term=source_instSpine args cursor term`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BULK_PIN_SPINE] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `cursor=LENGTH(args:kexpr list)-1` SUBST1_TAC THENL
   [ASM_ARITH_TAC;REWRITE_TAC[SOURCE_INST_SPINE_REVERSED_BULK]]);;
let SOURCE_CACHED_PIN_ARGS_EXACT = prove
 (`!pins lps us args cursor.source_cachedPinArgs pins lps us args cursor=
   source_cachedPure(MAP(\pin.source_instSpine args cursor(source_instantiateLevels lps us pin))pins)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CACHED_PIN_ARGS;SOURCE_BULK_PIN_SPINE_EXACT;MAP;SOURCE_CACHED_BIND;
    SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND]);;
let SOURCE_CACHED_IOTA_INDEX_SIMULATION = prove
 (`!mode env r d mI rP cnP ty margs idx st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d ty /\ ALL(source_frame d)margs /\ ALL(source_frame d)idx /\
   source_cachedIotaIndex r d mI rP cnP ty margs idx st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP cnP ty margs idx)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_IOTA_INDEX;SOURCE_CACHED_PI_RESIDUAL_EXACT;
    SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND;SOURCE_IOTA_INDEX_OK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum";PAIR_EQ;SOURCE_FUEL_RUNS_PURE] THENL
   [MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `source_piResidual margs ty`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE;injectivity "sum";PAIR_EQ;SOURCE_FUEL_RUNS_PURE] THEN
  REPEAT STRIP_TAC THEN TRY(ASM_MESON_TAC[]) THEN
  ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_LIST_SIMULATION;SOURCE_PI_RESIDUAL_FRAME;
    SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP;RULE_ALL_TAKE_DROP]);;
let source_cached_iota_inputs_theorems=[
 "SOURCE_BULK_RESIDUAL_EMPTY_HEAD",SOURCE_BULK_RESIDUAL_EMPTY_HEAD;
 "SOURCE_BULK_RESIDUAL_BVAR_REENTRY",SOURCE_BULK_RESIDUAL_BVAR_REENTRY;
 "SOURCE_BULK_PI_RESIDUAL_CHAINED",SOURCE_BULK_PI_RESIDUAL_CHAINED;
 "SOURCE_CACHED_PI_RESIDUAL_EXACT",SOURCE_CACHED_PI_RESIDUAL_EXACT;
 "SOURCE_INSTANTIATE_LIST_SNOC",SOURCE_INSTANTIATE_LIST_SNOC;
 "SOURCE_INST_SPINE_REVERSED_BULK",SOURCE_INST_SPINE_REVERSED_BULK;
 "SOURCE_BULK_PIN_SPINE_EXACT",SOURCE_BULK_PIN_SPINE_EXACT;
 "SOURCE_CACHED_PIN_ARGS_EXACT",SOURCE_CACHED_PIN_ARGS_EXACT;
 "SOURCE_CACHED_IOTA_INDEX_SIMULATION",SOURCE_CACHED_IOTA_INDEX_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED IOTA INPUTS VERIFIED] %s\n%!" name)source_cached_iota_inputs_theorems;;
