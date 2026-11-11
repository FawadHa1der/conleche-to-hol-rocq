(* The source's existing binder reader recovers precisely the normalized
   field telescope; the accepted return-head guard prevents extra binders. *)
open Con_leche;;
open Source_syntax;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_fields;;
open Source_hole_telescope;;
open Source_field_frames;;
open Source_telescope_read;;
let SOURCE_BINDERS_MK_PIS = prove
 (`!fs body. source_piBinders body=([],body) ==>
   source_piBinders(source_mkPis fs body)=(fs,body)`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[SOURCE_MK_PIS;SOURCE_PI_BINDERS;FST;SND]);;
let SOURCE_RETURN_READ_NO_PIS = prove
 (`!e d. source_nestResHead e ==> source_piBinders(source_readAt d e)=([],source_readAt d e)`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_RES_HEAD;getAppFn;SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_PI_BINDERS] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[SOURCE_PI_BINDERS]);;
let SOURCE_NORMALIZED_CTOR_BINDERS = prove
 (`!fs d body. source_rawFieldFrames d fs /\ source_frame(d+LENGTH fs)body /\ source_nestResHead body ==>
   source_piBinders(source_readAt d(source_closeTelescope fs d body))=
    (source_readFields d fs,source_readAt(d+LENGTH fs)body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_READ_CLOSE_TELESCOPE] THEN
  MATCH_MP_TAC SOURCE_BINDERS_MK_PIS THEN MATCH_MP_TAC SOURCE_RETURN_READ_NO_PIS THEN ASM_REWRITE_TAC[]);;
let source_ctor_telescope_theorems = [
 "SOURCE_BINDERS_MK_PIS",SOURCE_BINDERS_MK_PIS;
 "SOURCE_RETURN_READ_NO_PIS",SOURCE_RETURN_READ_NO_PIS;
 "SOURCE_NORMALIZED_CTOR_BINDERS",SOURCE_NORMALIZED_CTOR_BINDERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR TELESCOPE VERIFIED] %s\n%!" name)source_ctor_telescope_theorems;;
