(* Stored syntax, eta names and table references are carried by each
   literal mixed-fuel step. These are syntactic invariants, not semantic
   services supplied by a caller. *)
open Con_leche;;
open Source_fueled_run;;
open Source_resolution_eta_guards;;
open Source_resolution_stored;;
open Source_runtime_iota_shape;;
open Source_fueled_scopes;;
open Source_resolution_declaration_store;;
open Source_resolution_table_fold;;
open Source_resolution_table_store;;
open Source_resolution_eta_fold;;
open Source_eta_names_fold;;
open Source_resolution_formers;;
open Source_resolution_native;;
open Source_resolution_knot;;
let SOURCE_FUELED_PREFIX_METADATA = new_definition
 `source_fueledPrefixMetadata fe <=> source_fueledPrefixShape fe /\
   source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\
   source_fullTablesResolved fe /\ source_etaNames(source_flattenEnv fe)(source_flattenEnv fe)`;;
let SOURCE_FUELED_METADATA_EMPTY = prove
 (`source_fueledPrefixMetadata source_fullEmpty`,
  REWRITE_TAC[SOURCE_FUELED_PREFIX_METADATA] THEN
  MESON_TAC[SOURCE_FUELED_PREFIX_EMPTY;SOURCE_FULL_EMPTY_STORED_RESOLVED;
    SOURCE_FULL_EMPTY_TABLES_RESOLVED;SOURCE_FULL_EMPTY_ETA_NAMES]);;
let SOURCE_FUELED_METADATA_STEP = prove
 (`!decl r pins fe out. source_fueledPrefixMetadata fe /\ source_checkFullDecl r pins fe decl=INR out ==>
   source_fueledPrefixMetadata out`,
  REWRITE_TAC[SOURCE_FUELED_PREFIX_METADATA] THEN
  MESON_TAC[SOURCE_FUELED_PREFIX_STEP;SOURCE_FULL_DECL_STORED_RESOLVED;
    SOURCE_FULL_DECL_TABLES_RESOLVED;SOURCE_FULL_DECL_ETA_NAMES]);;
let SOURCE_FUELED_RUN_METADATA = prove
 (`!ds mode pins fe out. source_fueledPrefixMetadata fe /\ source_fueledRun mode pins ds fe out ==>
   source_fueledPrefixMetadata out`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_FUELED_RUN_NIL;SOURCE_FUELED_RUN_CONS] THEN
  ASM_MESON_TAC[SOURCE_FUELED_METADATA_STEP]);;
let SOURCE_FUELED_ACCEPTED_METADATA = prove
 (`!ds mode pins out. source_fueledRun mode pins ds source_fullEmpty out ==>
   source_fueledPrefixMetadata out`,
  MESON_TAC[SOURCE_FUELED_RUN_METADATA;SOURCE_FUELED_METADATA_EMPTY]);;
let SOURCE_FUELED_RESOLUTION_METADATA = prove
 (`!fe. source_fueledPrefixMetadata fe ==>
   source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\
   source_resolutionProjections(source_flattenEnv fe)(source_flattenEnv fe) /\
   source_resolutionInstalledHeads(source_flattenEnv fe)(source_flattenEnv fe)`,
  REWRITE_TAC[SOURCE_FUELED_PREFIX_METADATA;SOURCE_FUELED_PREFIX_SHAPE;SOURCE_RUNTIME_IOTA_SHAPE] THEN
  MESON_TAC[SOURCE_FULL_PROJECTION_RESOLVED;SOURCE_STORED_ETA_INSTALLED_HEADS]);;
let SOURCE_FUELED_RESOLUTION_KNOT = prove
 (`!fe S cval mode fuel. source_fueledPrefixMetadata fe /\
   source_natCertified S cval(source_flattenEnv fe) /\ source_wfCertified S cval(source_flattenEnv fe) ==>
   source_resolutionCalls(source_flattenEnv fe)(source_flattenEnv fe)(source_pureKnot mode fuel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RESOLUTION_KNOT THEN
  REWRITE_TAC[SOURCE_RESOLUTION_STORED] THEN
  ASM_MESON_TAC[SOURCE_FUELED_RESOLUTION_METADATA;SOURCE_STORED_RESOLVED_SERVICES;SOURCE_NATIVE_CERTIFIED_RESOLUTION]);;
let SOURCE_FUELED_FORMER_RESOLUTION_KNOT = prove
 (`!base S cval r p isRec out cvs p1 mode fuel. source_fueledPrefixMetadata base /\
   source_natCertified S cval(source_flattenEnv base) /\ source_wfCertified S cval(source_flattenEnv base) /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) ==>
   source_resolutionCalls(source_flattenEnv base)out(source_pureKnot mode fuel)`,
  MESON_TAC[SOURCE_FUELED_RESOLUTION_METADATA;SOURCE_ACCEPTED_FORMERS_RESOLVING_KNOT]);;
let source_fueled_resolution_theorems=[
 "SOURCE_FUELED_METADATA_EMPTY",SOURCE_FUELED_METADATA_EMPTY;
 "SOURCE_FUELED_METADATA_STEP",SOURCE_FUELED_METADATA_STEP;
 "SOURCE_FUELED_RUN_METADATA",SOURCE_FUELED_RUN_METADATA;
 "SOURCE_FUELED_ACCEPTED_METADATA",SOURCE_FUELED_ACCEPTED_METADATA;
 "SOURCE_FUELED_RESOLUTION_METADATA",SOURCE_FUELED_RESOLUTION_METADATA;
 "SOURCE_FUELED_RESOLUTION_KNOT",SOURCE_FUELED_RESOLUTION_KNOT;
 "SOURCE_FUELED_FORMER_RESOLUTION_KNOT",SOURCE_FUELED_FORMER_RESOLUTION_KNOT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED RESOLUTION VERIFIED] %s\n%!" name)source_fueled_resolution_theorems;;
