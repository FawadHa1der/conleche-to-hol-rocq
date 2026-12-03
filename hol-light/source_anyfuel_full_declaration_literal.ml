(* Source-only same-statement consumer of the literal arbitrary-fuel graph/
   table connection. Each accepted declaration retains its own successful
   fuel, and history is proved along the actual mixed-fuel run. No common
   fuel or semantic callback is assumed. Uncompiled/unsealed. *)
(* The seven literal declaration constructors preserve constructed native
   history for any successful current fuel. The witness form matches the
   production cached-to-pure boundary without selecting a common fuel. *)
open Con_leche;;
open Source_context_exact;;
open Source_fueled_full_axiom;;
open Source_fueled_full_values;;
open Source_container_history_full_basis;;
open Source_anyfuel_full_inductive_literal;;
let SOURCE_ANYFUEL_FULL_DECLARATION_LITERAL = prove
 (`!decl S cval fe out mode fuel pins ds blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_fueledRun mode pins ds source_fullEmpty fe /\
   source_checkFullDecl(source_pureKnot mode fuel)pins fe decl=INR out ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_MESON_TAC[SOURCE_FUELED_FULL_AXIOM];
    ASM_MESON_TAC[SOURCE_FUELED_FULL_DEFINITION];
    ASM_MESON_TAC[SOURCE_FUELED_FULL_THEOREM];
    ASM_MESON_TAC[SOURCE_FUELED_FULL_OPAQUE];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_BASIS];
    ASM_MESON_TAC[SOURCE_ANYFUEL_FULL_INDUCTIVE_LITERAL];
    ASM_MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_QUOTIENT]]);;
let SOURCE_ANYFUEL_DECLARATION_WITNESS_LITERAL = prove
 (`!decl S cval fe out mode pins ds blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   source_fueledRun mode pins ds source_fullEmpty fe /\
   (?fuel. source_checkFullDecl(source_pureKnot mode fuel)pins fe decl=INR out) ==>
   ?next nextBlocks. source_containerHistoryInstalledState S(source_flattenEnv out)next nextBlocks`,
  MESON_TAC[SOURCE_ANYFUEL_FULL_DECLARATION_LITERAL]);;
let source_anyfuel_full_declaration_literal_theorems=[
 "SOURCE_ANYFUEL_FULL_DECLARATION_LITERAL",SOURCE_ANYFUEL_FULL_DECLARATION_LITERAL;
 "SOURCE_ANYFUEL_DECLARATION_WITNESS_LITERAL",SOURCE_ANYFUEL_DECLARATION_WITNESS_LITERAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL DECLARATION VERIFIED] %s\n%!" name)source_anyfuel_full_declaration_literal_theorems;;
