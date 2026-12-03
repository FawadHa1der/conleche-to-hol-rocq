(* Source-only connection through concrete quotient/native execution consumers. *)
(* Source-only downstream connection to the joint concrete table invariant.
   All original HOL quotations are unchanged; not compiled or kernel checked. *)
(* Source-only checked-context integration. Original HOL quotations are
   unchanged; explicit premises come from the actual local context.
   No compiler/kernel execution or endpoint closure is claimed. *)
(* Source-only connection through concrete static/table input proofs.
   All HOL quotations are unchanged. This derivative is uncompiled/unsealed. *)
(* Source-only separately named composition through the explicit graph-kit
   clauses adapter. Original archived source and every HOL statement remain
   unchanged; only OCaml provider/theorem bindings and export labels differ.
   This file has not been compiled or executed. *)
(* The replacement set-theory core reaches the actual unrestricted source
   declaration fold through its constructed native history. These results
   do not impose the old primitive-only declaration predicate. *)
open Con_leche;;
open Source_context_exact;;
open Checker_foundation;;
open Graded_kernel;;
open Source_container_history_full_fold_runtime_joined;;
open Source_container_history_installed_state;;
open Source_container_history_state;;
open Source_container_history_services;;
let SOURCE_CONTAINER_INITIAL_MODEL_RUNTIME_JOINED = prove
 (`!ds S mode pins out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out ==>
   EnvModel S(source_flattenEnv out)`,
  REWRITE_TAC[ENVMODEL_DEF] THEN
  MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_FOLD_RUNTIME_JOINED;SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;
    SOURCE_CONTAINER_HISTORY_STATE;GEM_LEGACY]);;
let SOURCE_CONTAINER_INITIAL_KNOT_RUNTIME_JOINED = prove
 (`!ds S mode pins out.
   SetTheory S /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out ==>
   ?cval. !phi fuel checks. source_verifiedChecks checks ==>
    source_callsSound S cval(source_flattenEnv out)phi(source_pureKnot checks fuel)`,
  MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_FOLD_RUNTIME_JOINED;SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;
    SOURCE_CONTAINER_HISTORY_STATE_KNOT]);;
let SOURCE_CONTAINER_INITIAL_NO_FALSE_RUNTIME_JOINED = prove
 (`!ds S mode pins out ci.
   SetTheory S /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out /\
   MEM ci(env_consts(source_flattenEnv out)) /\ cv_type(toConstantVal ci)=EConst falseName[] ==> F`,
  MESON_TAC[SOURCE_CONTAINER_INITIAL_MODEL_RUNTIME_JOINED;MODEL_OF_ENVMODEL;NO_CONSTANT_OF_FALSE]);;
let SOURCE_CONTAINER_INITIAL_MODEL_FROM_CORE_RUNTIME_JOINED = prove
 (`!C ds mode pins out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out ==>
   EnvModel(ST_ops C)(source_flattenEnv out)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_CONTAINER_INITIAL_MODEL_RUNTIME_JOINED]);;
let SOURCE_CONTAINER_INITIAL_KNOT_FROM_CORE_RUNTIME_JOINED = prove
 (`!C ds mode pins out.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out ==>
   ?cval. !phi fuel checks. source_verifiedChecks checks ==>
    source_callsSound(ST_ops C)cval(source_flattenEnv out)phi(source_pureKnot checks fuel)`,
  MESON_TAC[ST_FROM_CORE;SOURCE_CONTAINER_INITIAL_KNOT_RUNTIME_JOINED]);;
let SOURCE_CONTAINER_INITIAL_NO_FALSE_FROM_CORE_RUNTIME_JOINED = prove
 (`!C ds mode pins out ci.
   SetTheoryCore(C:V set_core) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR out /\
   MEM ci(env_consts(source_flattenEnv out)) /\ cv_type(toConstantVal ci)=EConst falseName[] ==> F`,
  MESON_TAC[ST_FROM_CORE;SOURCE_CONTAINER_INITIAL_NO_FALSE_RUNTIME_JOINED]);;
let source_container_history_initial_runtime_joined_theorems=[
 "SOURCE_CONTAINER_INITIAL_MODEL_RUNTIME_JOINED",SOURCE_CONTAINER_INITIAL_MODEL_RUNTIME_JOINED;
 "SOURCE_CONTAINER_INITIAL_KNOT_RUNTIME_JOINED",SOURCE_CONTAINER_INITIAL_KNOT_RUNTIME_JOINED;
 "SOURCE_CONTAINER_INITIAL_NO_FALSE_RUNTIME_JOINED",SOURCE_CONTAINER_INITIAL_NO_FALSE_RUNTIME_JOINED;
 "SOURCE_CONTAINER_INITIAL_MODEL_FROM_CORE_RUNTIME_JOINED",SOURCE_CONTAINER_INITIAL_MODEL_FROM_CORE_RUNTIME_JOINED;
 "SOURCE_CONTAINER_INITIAL_KNOT_FROM_CORE_RUNTIME_JOINED",SOURCE_CONTAINER_INITIAL_KNOT_FROM_CORE_RUNTIME_JOINED;
 "SOURCE_CONTAINER_INITIAL_NO_FALSE_FROM_CORE_RUNTIME_JOINED",SOURCE_CONTAINER_INITIAL_NO_FALSE_FROM_CORE_RUNTIME_JOINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER INITIAL HISTORY CLAUSES VERIFIED] %s\n%!" name)source_container_history_initial_runtime_joined_theorems;;
