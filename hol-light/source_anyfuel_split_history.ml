(* The literal two-phase witness run supplies a mixed-fuel declaration run.
   Cached execution must establish these operational witnesses separately;
   this theorem does not assume or claim a cached-core refinement. *)
open Con_leche;;
open Source_fueled_split;;
open Source_full_invariant;;
open Source_table_invariant;;
open Source_anyfuel_history_run;;
open Source_anyfuel_initial;;
let SOURCE_ANYFUEL_SPLIT_HISTORY = prove
 (`!S mode pins ds j out pending.
   SetTheory S /\ source_verifiedChecks mode /\
   source_fueledSplitRun mode pins ds(0,source_fullEmpty,[])(j,out,pending) /\
   ALL(source_fueledPendingChecked mode out)pending ==>
   ?cval blocks. source_containerHistoryInstalledState S(source_flattenEnv out)cval blocks`,
  MESON_TAC[SOURCE_FUELED_SPLIT_REFINEMENT;SOURCE_FULL_EMPTY_TABLES_WF;SOURCE_ANYFUEL_HISTORY_RUN]);;
let SOURCE_ANYFUEL_SPLIT_MODEL_FROM_CORE = prove
 (`!C mode pins ds j out pending.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_fueledSplitRun mode pins ds(0,source_fullEmpty,[])(j,out,pending) /\
   ALL(source_fueledPendingChecked mode out)pending ==>
   EnvModel(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FUELED_SPLIT_REFINEMENT;SOURCE_FULL_EMPTY_TABLES_WF;SOURCE_ANYFUEL_INITIAL_MODEL_FROM_CORE]);;
let SOURCE_ANYFUEL_SPLIT_NO_FALSE_FROM_CORE = prove
 (`!C mode pins ds j out pending ci.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_fueledSplitRun mode pins ds(0,source_fullEmpty,[])(j,out,pending) /\
   ALL(source_fueledPendingChecked mode out)pending /\
   MEM ci(env_consts(source_flattenEnv out)) /\ cv_type(toConstantVal ci)=EConst falseName[] ==> F`,
  MESON_TAC[SOURCE_FUELED_SPLIT_REFINEMENT;SOURCE_FULL_EMPTY_TABLES_WF;SOURCE_ANYFUEL_INITIAL_NO_FALSE_FROM_CORE]);;
let source_anyfuel_split_history_theorems=[
 "SOURCE_ANYFUEL_SPLIT_HISTORY",SOURCE_ANYFUEL_SPLIT_HISTORY;
 "SOURCE_ANYFUEL_SPLIT_MODEL_FROM_CORE",SOURCE_ANYFUEL_SPLIT_MODEL_FROM_CORE;
 "SOURCE_ANYFUEL_SPLIT_NO_FALSE_FROM_CORE",SOURCE_ANYFUEL_SPLIT_NO_FALSE_FROM_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL SPLIT HISTORY VERIFIED] %s\n%!" name)source_anyfuel_split_history_theorems;;
