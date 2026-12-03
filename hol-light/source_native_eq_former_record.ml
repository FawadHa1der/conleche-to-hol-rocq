(* Eq basis installation can retain a real native former record once its
   actual lookup, native reading and historical transfer are established. *)
open Con_leche;;

open Source_native_eq_datum;;
open Source_native_eq_core;;
open Source_native_eq_signature;;
open Source_native_eq_value;;
open Source_stored_lfp_state;;
open Source_stored_lfp_data;;
let SOURCE_NATIVE_EQ_FORMER_RECORD = prove
 (`!S cval env out nextval. SetTheory S /\ Env_find out eqName=SOME eqCI /\
   (!phi. nextval eqName phi=eqVal S phi) /\ GradedTransfer S cval env nextval out ==>
   source_lfpFormerRecord S(source_nativeEqDatum S cval env)out nextval`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_LFP_MEMBERS;LENGTH;ONE] THEN
  ASM_SIMP_TAC[SOURCE_NATIVE_EQ_CORE;SOURCE_NATIVE_EQ_PARAMETER_COHERENCE] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`out:kenv`]
    SOURCE_NATIVE_EQ_FORMER_SYNTAX) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NATIVE_EQ_FORMER_VALUES THEN ASM_REWRITE_TAC[]);;
let source_native_eq_former_record_theorems=["SOURCE_NATIVE_EQ_FORMER_RECORD",SOURCE_NATIVE_EQ_FORMER_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NATIVE EQ FORMER RECORD VERIFIED] %s\n%!" name)source_native_eq_former_record_theorems;;
