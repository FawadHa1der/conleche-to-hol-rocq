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
(* Every literal declaration constructor preserves some concretely
   constructed reading and stored native data, using its actual branch. *)
open Con_leche;;
open Source_context_exact;;
open Source_container_history_full_axiom;;
open Source_container_history_full_values;;
open Source_container_history_full_runtime_executed;;
open Source_container_history_full_basis;;
open Source_container_history_full_inductive_table_joined;;
let SOURCE_CONTAINER_HISTORY_FULL_DECLARATION_RUNTIME_JOINED = prove
 (`!decl S cval fe out mode pins ds blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR fe /\
   source_checkFullDecl(source_core mode)pins fe decl=INR out ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_AXIOM];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_DEFINITION_EXECUTED];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_THEOREM];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_OPAQUE];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_BASIS];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_INDUCTIVE_TABLE_JOINED];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_QUOTIENT_EXECUTED]]);;
let source_container_history_full_declaration_runtime_joined_theorems=[
 "SOURCE_CONTAINER_HISTORY_FULL_DECLARATION_RUNTIME_JOINED",SOURCE_CONTAINER_HISTORY_FULL_DECLARATION_RUNTIME_JOINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FULL DECLARATION HISTORY CLAUSES VERIFIED] %s\n%!" name)source_container_history_full_declaration_runtime_joined_theorems;;
