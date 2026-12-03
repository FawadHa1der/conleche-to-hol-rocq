(* Operational prefix provenance for constructor installation. The prior
   prefix need not share the current declaration's fuel. Its syntax facts
   follow from the literal run, not from a supplied checker callback. *)
open Con_leche;;
open Source_fueled_run;;
open Source_fueled_scopes;;
open Source_fueled_resolution;;
let SOURCE_ANYFUEL_PREFIX = new_definition
 `source_anyFuelPrefix ds pins base <=> ?mode. source_fueledRun mode pins ds source_fullEmpty base`;;
let SOURCE_ANYFUEL_PREFIX_OF_RUN = prove
 (`!ds mode pins base. source_fueledRun mode pins ds source_fullEmpty base ==>
   source_anyFuelPrefix ds pins base`,
  REWRITE_TAC[SOURCE_ANYFUEL_PREFIX] THEN MESON_TAC[]);;
let SOURCE_ANYFUEL_PREFIX_METADATA = prove
 (`!ds pins base. source_anyFuelPrefix ds pins base ==> source_fueledPrefixMetadata base`,
  REWRITE_TAC[SOURCE_ANYFUEL_PREFIX] THEN MESON_TAC[SOURCE_FUELED_ACCEPTED_METADATA]);;
let SOURCE_ANYFUEL_PREFIX_SHAPE = prove
 (`!ds pins base. source_anyFuelPrefix ds pins base ==> source_fueledPrefixShape base`,
  MESON_TAC[SOURCE_ANYFUEL_PREFIX_METADATA;SOURCE_FUELED_PREFIX_METADATA]);;
let source_anyfuel_prefix_theorems=[
 "SOURCE_ANYFUEL_PREFIX_OF_RUN",SOURCE_ANYFUEL_PREFIX_OF_RUN;
 "SOURCE_ANYFUEL_PREFIX_METADATA",SOURCE_ANYFUEL_PREFIX_METADATA;
 "SOURCE_ANYFUEL_PREFIX_SHAPE",SOURCE_ANYFUEL_PREFIX_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL PREFIX VERIFIED] %s\n%!" name)source_anyfuel_prefix_theorems;;
