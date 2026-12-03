(* Source-only same-statement consumer of the literal arbitrary-fuel graph/
   table connection. Each accepted declaration retains its own successful
   fuel, and history is proved along the actual mixed-fuel run. No common
   fuel or semantic callback is assumed. Uncompiled/unsealed. *)
(* Literal pinned and generated inductive branches consume the current
   successful fuel and the actual mixed-fuel prefix, with no bound. *)
open Con_leche;;
open Source_context_exact;;
open Source_anyfuel_prefix;;
open Source_anyfuel_prefix_step;;
open Source_anyfuel_container_history_actual_block_tail_literal;;
open Source_container_history_full_basis;;
open Source_full_dispatch;;
open Source_inference;;
let SOURCE_ANYFUEL_FULL_INDUCTIVE_LITERAL = prove
 (`!S cval fe out mode fuel pins block np ds blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_fueledRun mode pins ds source_fullEmpty fe /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclInd block np)=INR out ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fueledRun mode pins(APPEND ds[DeclInd block np])source_fullEmpty out`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ANYFUEL_PREFIX_EXTEND];ALL_TAC] THEN
  SUBGOAL_THEN `source_anyFuelPrefix ds pins fe /\
    source_anyFuelPrefix(APPEND ds[DeclInd block np])pins out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ANYFUEL_PREFIX_OF_RUN];ALL_TAC] THEN
  (source_context_tactic(fun local -> MP_TAC(local `source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclInd block np)=INR out`))) THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_INDUCTIVE_RUN] THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `kind:basis_kind` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `p:source_block_shape` STRIP_ASSUME_TAC)))) THENL
   [MAP_EVERY EXISTS_TAC[`source_basisReading kind S cval`;
      `source_basisContainerData kind S cval(source_flattenEnv fe)blocks`] THEN
    MP_TAC(SPECL[`kind:basis_kind`;`S:st_ops`;`cval:kname->(kname->num)->V`;
      `fe:source_full_env`;`out:source_full_env`;`source_pureKnot mode fuel`;`pins:nat_pin_set list`;
      `block:constant_info list`;`np:num`;`blocks:source_lfp_datum list`]
      SOURCE_CONTAINER_HISTORY_FULL_PINNED_INDUCTIVE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]];
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;
      `APPEND ds[DeclInd block np]`;`pins:nat_pin_set list`;`fe:source_full_env`;
      `p:source_block_shape`;`mode:source_mode`;`fuel:num`;`blocks:source_lfp_datum list`;
      `block:constant_info list`;`np:num`;`out:source_full_env`]
      SOURCE_ANYFUEL_CONTAINER_HISTORY_ACTUAL_BLOCK_LITERAL) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]]);;
let source_anyfuel_full_inductive_literal_theorems=[
 "SOURCE_ANYFUEL_FULL_INDUCTIVE_LITERAL",SOURCE_ANYFUEL_FULL_INDUCTIVE_LITERAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL FULL INDUCTIVE VERIFIED] %s\n%!" name)source_anyfuel_full_inductive_literal_theorems;;
