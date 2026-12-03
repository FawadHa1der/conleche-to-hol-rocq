(* Successful cached checks expose an existential fuel. Native history
   preservation consumes that witness directly, with no fixed-fuel cast.
   General generated inductives use the separate block history path. *)
open Con_leche;;
open Source_fueled_full_axiom;;
open Source_fueled_full_values;;
open Source_container_history_full_basis;;
let SOURCE_FUELED_AXIOM_WITNESS = prove
 (`!S cval fe out mode pins cv blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   (?fuel. source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclAxiom cv)=INR out) ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (source_axiomStageReading S cval(source_flattenEnv fe)cv)blocks`,
  MESON_TAC[SOURCE_FUELED_FULL_AXIOM]);;
let SOURCE_FUELED_DEFINITION_WITNESS = prove
 (`!S cval fe out mode pins cv value hint blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   (?fuel. source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclDefn cv value hint)=INR out) ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)blocks`,
  MESON_TAC[SOURCE_FUELED_FULL_DEFINITION]);;
let SOURCE_FUELED_OPAQUE_WITNESS = prove
 (`!S cval fe out mode pins cv value blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   (?fuel. source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclOpaque cv value)=INR out) ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)blocks`,
  MESON_TAC[SOURCE_FUELED_FULL_OPAQUE]);;
let SOURCE_FUELED_THEOREM_WITNESS = prove
 (`!S cval fe out mode pins cv value blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_verifiedChecks mode /\
   (?fuel. source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclThm cv value)=INR out) ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)
    (extend_cval(cv_name cv)(source_valueReading S cval(source_flattenEnv fe)value)cval)blocks`,
  MESON_TAC[SOURCE_FUELED_FULL_THEOREM]);;
let SOURCE_FUELED_BASIS_WITNESS = prove
 (`!kind S cval fe out mode pins blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   (?fuel. source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclBasis kind)=INR out) ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)(source_basisReading kind S cval)
    (source_basisContainerData kind S cval(source_flattenEnv fe)blocks)`,
  MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_BASIS]);;
let SOURCE_FUELED_QUOTIENT_WITNESS = prove
 (`!kind cv S cval fe out mode pins blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   (?fuel. source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclQuot kind cv)=INR out) ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)(source_quotientReading kind S cval)blocks`,
  MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_QUOTIENT]);;
let SOURCE_FUELED_PINNED_INDUCTIVE_WITNESS = prove
 (`!kind S cval fe out mode pins block np blocks.
   SetTheory S /\ source_containerHistoryInstalledState S(source_flattenEnv fe)cval blocks /\
   source_basisPinHit block=SOME kind /\
   (?fuel. source_checkFullDecl(source_pureKnot mode fuel)pins fe(DeclInd block np)=INR out) ==>
   source_containerHistoryInstalledState S(source_flattenEnv out)(source_basisReading kind S cval)
    (source_basisContainerData kind S cval(source_flattenEnv fe)blocks)`,
  MESON_TAC[SOURCE_CONTAINER_HISTORY_FULL_PINNED_INDUCTIVE]);;
let source_fueled_value_witness_theorems=[
 "SOURCE_FUELED_AXIOM_WITNESS",SOURCE_FUELED_AXIOM_WITNESS;
 "SOURCE_FUELED_DEFINITION_WITNESS",SOURCE_FUELED_DEFINITION_WITNESS;
 "SOURCE_FUELED_OPAQUE_WITNESS",SOURCE_FUELED_OPAQUE_WITNESS;
 "SOURCE_FUELED_THEOREM_WITNESS",SOURCE_FUELED_THEOREM_WITNESS;
 "SOURCE_FUELED_BASIS_WITNESS",SOURCE_FUELED_BASIS_WITNESS;
 "SOURCE_FUELED_QUOTIENT_WITNESS",SOURCE_FUELED_QUOTIENT_WITNESS;
 "SOURCE_FUELED_PINNED_INDUCTIVE_WITNESS",SOURCE_FUELED_PINNED_INDUCTIVE_WITNESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FUELED VALUE WITNESS VERIFIED] %s\n%!" name)source_fueled_value_witness_theorems;;
