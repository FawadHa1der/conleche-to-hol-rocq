(* Proof irrelevance for the concrete recursion: only the bounded semantic
   induction hypotheses remain, with no abstract recursion or point premise. *)
open Con_leche;;
open Source_claims;;
open Source_prop_execution;;
open Source_knot;;
open Source_knot_shapes;;
let SOURCE_KNOT_PROOF_IRRELEVANCE = prove
 (`!S cval mode env phi limit fuel d a b. SetTheory S /\
    (!n d e t. n <= limit /\ source_call_inferio (source_pureKnot mode n) env d e = INR t ==> source_ioClaim S cval env phi d e t) /\
    (!n d e e'. n <= limit /\ source_call_whnf (source_pureKnot mode n) env d e = INR e' ==> source_redClaim S cval env phi d e e') /\
    fuel <= limit /\ source_proofIrrel (source_pureKnot mode fuel) env d a b = INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `source_pureKnot mode`; `env:kenv`; `phi:kname->num`;
    `limit:num`; `fuel:num`; `d:num`; `a:kexpr`; `b:kexpr`] SOURCE_PROOF_IRREL_FUEL) THEN
  ASM_REWRITE_TAC[SOURCE_KNOT_HEREDITARY_RECURSION]);;
let SOURCE_KNOT_IO_UNCHECKED_LET = prove
 (`!mode env. source_call_inferio (source_pureKnot mode 2) env 0
    (ELet (EBVar 99) (EBVar 88) (ESort LZero)) = INR (ESort (LSucc LZero))`,
  REWRITE_TAC[num_CONV `2`; ONE; SOURCE_KNOT_IO_LET; SOURCE_INST1;
    SOURCE_KNOT_IO_SLOT; SOURCE_INFER_ONLY_BODY; SOURCE_INFER_BODY]);;
let SOURCE_KNOT_FULL_CHECKS_LET = prove
 (`!mode env. source_call_infer (source_pureKnot mode 2) env 0
    (ELet (EBVar 99) (EBVar 88) (ESort LZero)) = source_fail SourceUnsupported SourceCoreReductionUnsupported`,
  REWRITE_TAC[num_CONV `2`; ONE; SOURCE_KNOT_INFER_SLOT; SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY;
    SOURCE_FAIL; SOURCE_BIND_INL]);;
let source_knot_prop_theorems = [
 "SOURCE_KNOT_PROOF_IRRELEVANCE",SOURCE_KNOT_PROOF_IRRELEVANCE;
 "SOURCE_KNOT_IO_UNCHECKED_LET",SOURCE_KNOT_IO_UNCHECKED_LET;
 "SOURCE_KNOT_FULL_CHECKS_LET",SOURCE_KNOT_FULL_CHECKS_LET];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE KNOT PROP VERIFIED] %s\n%!" name) source_knot_prop_theorems;;
