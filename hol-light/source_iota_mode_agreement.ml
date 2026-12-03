(* Major preparation and recursor firing inspect only the verification flag.
   The actual recursive-call interface remains fixed, so eager and ordinary
   runtime modes can use a historical generation record from either mode. *)
open Con_leche;;
open Source_major;;
open Source_iota;;
open Source_lambda;;
let SOURCE_PREPARE_MAJOR_MODE_AGREEMENT = prove
 (`!mode other r env d name rules major.
   (source_verifiedChecks mode <=> source_verifiedChecks other) ==>
   source_prepareMajor mode r env d name rules major=
   source_prepareMajor other r env d name rules major`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_PREPARE_MAJOR;SOURCE_MAJOR_TO_CTOR;SOURCE_CHECKED_FABRICATION] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_IOTA_PREPARED_MODE_AGREEMENT = prove
 (`!mode other r env d cv mi rp rules us args major.
   (source_verifiedChecks mode <=> source_verifiedChecks other) ==>
   source_iotaPrepared mode r env d cv mi rp rules us args major=
   source_iotaPrepared other r env d cv mi rp rules us args major`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_IOTA_PREPARED;SOURCE_FIRE_CHECK] THEN ASM_REWRITE_TAC[]);;
let SOURCE_RUN_IOTA_MODE_AGREEMENT = prove
 (`!mode other r env d e.
   (source_verifiedChecks mode <=> source_verifiedChecks other) ==>
   source_runIota mode r env d e=source_runIota other r env d e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC;SOURCE_IOTA_PREPARED;SOURCE_FIRE_CHECK;
    SOURCE_PREPARE_MAJOR;SOURCE_MAJOR_TO_CTOR;SOURCE_CHECKED_FABRICATION] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_RUN_IOTA_VERIFIED_MODES = prove
 (`!mode other r env d e. source_verifiedChecks mode /\ source_verifiedChecks other ==>
   source_runIota mode r env d e=source_runIota other r env d e`,
  MESON_TAC[SOURCE_RUN_IOTA_MODE_AGREEMENT]);;
let source_iota_mode_agreement_theorems=[
 "SOURCE_PREPARE_MAJOR_MODE_AGREEMENT",SOURCE_PREPARE_MAJOR_MODE_AGREEMENT;
 "SOURCE_IOTA_PREPARED_MODE_AGREEMENT",SOURCE_IOTA_PREPARED_MODE_AGREEMENT;
 "SOURCE_RUN_IOTA_MODE_AGREEMENT",SOURCE_RUN_IOTA_MODE_AGREEMENT;
 "SOURCE_RUN_IOTA_VERIFIED_MODES",SOURCE_RUN_IOTA_VERIFIED_MODES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE IOTA MODE AGREEMENT VERIFIED] %s\n%!" name)source_iota_mode_agreement_theorems;;
