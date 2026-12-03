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
(* Both literal full-inductive branches preserve an installed native
   history: pinned basis dispatch, or the actual recognized block run. *)
open Con_leche;;
open Source_context_exact;;
open Source_container_history_actual_block_tail_table_joined;;
open Source_container_history_full_basis;;
open Source_full_dispatch;;
open Source_inference;;
let SOURCE_CONTAINER_HISTORY_FULL_INDUCTIVE_TABLE_JOINED = prove
 (`!S cval fe out mode pins block np ds blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR fe /\
   source_checkFullDecl(source_core mode)pins fe(DeclInd block np)=INR out ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkFullFold(source_core mode)pins source_fullEmpty
    (APPEND ds[DeclInd block np])=INR out` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_FULL_FOLD_APPEND;SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_INR];ALL_TAC] THEN
  (source_context_tactic(fun source_assumption -> MP_TAC(source_assumption `source_checkFullDecl(source_core mode)pins fe(DeclInd block np)=INR out`))) THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_INDUCTIVE_RUN] THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `kind:basis_kind` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `p:source_block_shape` STRIP_ASSUME_TAC)))) THENL
   [MAP_EVERY EXISTS_TAC[`source_basisReading kind S cval`;
      `source_basisContainerData kind S cval(source_flattenEnv fe)blocks`] THEN
    MP_TAC(SPECL[`kind:basis_kind`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `fe:source_full_env`;`out:source_full_env`;`source_core mode`;`pins:nat_pin_set list`;
      `block:constant_info list`;`np:num`;`blocks:source_lfp_datum list`]
      SOURCE_CONTAINER_HISTORY_FULL_PINNED_INDUCTIVE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;
      `APPEND ds[DeclInd block np]`;`pins:nat_pin_set list`;`fe:source_full_env`;
      `p:source_block_shape`;`mode:source_mode`;`blocks:source_lfp_datum list`;
      `block:constant_info list`;`np:num`;`out:source_full_env`]
      SOURCE_CONTAINER_HISTORY_ACTUAL_BLOCK_TABLE_JOINED) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]]);;
let source_container_history_full_inductive_table_joined_theorems=[
 "SOURCE_CONTAINER_HISTORY_FULL_INDUCTIVE_TABLE_JOINED",SOURCE_CONTAINER_HISTORY_FULL_INDUCTIVE_TABLE_JOINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FULL INDUCTIVE HISTORY CLAUSES VERIFIED] %s\n%!" name)source_container_history_full_inductive_table_joined_theorems;;
