(* Kernel/CheckDecl.lean quotient records. Only the type slot installs the
   complete package; the other canonical records check and keep the environment. *)
open Con_leche;;
open Source_inference;;
open Source_pins;;
open Source_canon_info;;
open Graded_kernel;;
open Source_basis_stage;;
open Source_value_scope;;
open Source_basis_model;;
let SOURCE_CHECK_QUOTIENT = new_definition
 `source_checkQuotient env k cv = if source_quotPinHit k cv then
   if k=QType then source_checkBasis env BasisQuot else INR env
   else source_fail SourceUnsupported SourceFormerTelescope`;;
let SOURCE_CHECK_QUOTIENT_SOUND = new_definition
 `source_checkQuotientSound env cv=if source_canonInfoFast (CIAxiom cv) q_soundRaw then INR env
   else source_fail SourceUnsupported SourceFormerTelescope`;;
let SOURCE_QUOTIENT_READING = new_definition
 `source_quotientReading k S cval=if k=QType then source_basisReading BasisQuot S cval else cval`;;
let SOURCE_CHECK_QUOTIENT_RUN = prove
 (`!env k cv out. source_checkQuotient env k cv=INR out <=> source_quotPinHit k cv /\
    ((k=QType /\ source_checkBasis env BasisQuot=INR out) \/ (~(k=QType) /\ out=env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_QUOTIENT] THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FAIL; distinctness "sum"; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CHECK_QUOTIENT_SOUND_RUN = prove
 (`!env cv out. source_checkQuotientSound env cv=INR out <=>
   source_canonInfo (CIAxiom cv)=source_canonInfo q_soundRaw /\ out=env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_QUOTIENT_SOUND] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FAIL; distinctness "sum"; injectivity "sum"; GSYM SOURCE_CANON_INFO_FAST_EXACT] THEN MESON_TAC[]);;
let SOURCE_CHECK_QUOTIENT_GRADED = prove
 (`!env k cv out S cval. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   source_checkQuotient env k cv=INR out ==>
   GradedEnvModel S out (source_quotientReading k S cval) /\ source_envScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN; SOURCE_QUOTIENT_READING] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BASIS_GRADED_SCOPED]);;
let SOURCE_CHECK_QUOTIENT_SOUND_GRADED = prove
 (`!env cv out S cval. GradedEnvModel S env cval /\ source_envScoped env /\
   source_checkQuotientSound env cv=INR out ==> GradedEnvModel S out cval /\ source_envScoped out`,
  MESON_TAC[SOURCE_CHECK_QUOTIENT_SOUND_RUN]);;
let SOURCE_CHECK_QUOTIENT_DECLINE = prove
 (`!env k cv. ~source_quotPinHit k cv ==>
   source_checkQuotient env k cv=source_fail SourceUnsupported SourceFormerTelescope`,
  SIMP_TAC[SOURCE_CHECK_QUOTIENT]);;
let SOURCE_CHECK_QUOTIENT_NON_TYPE = prove
 (`!env k. ~(k=QType) ==> source_checkQuotient env k (source_quotPin k)=INR env`,
  SIMP_TAC[SOURCE_CHECK_QUOTIENT; SOURCE_QUOT_PIN_SELF]);;
let SOURCE_CHECK_QUOTIENT_TYPE = prove
 (`!env. source_checkQuotient env QType (source_quotPin QType)=source_checkBasis env BasisQuot`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT; SOURCE_QUOT_PIN_SELF]);;
let SOURCE_CHECK_QUOTIENT_SOUND_PIN = prove
 (`!env. source_checkQuotientSound env (toConstantVal q_soundRaw)=INR env`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_SOUND; SOURCE_CANON_INFO_FAST_EXACT; q_soundRaw; toConstantVal]);;
let source_quotient_stage_theorems = [
 "SOURCE_CHECK_QUOTIENT_RUN",SOURCE_CHECK_QUOTIENT_RUN;
 "SOURCE_CHECK_QUOTIENT_SOUND_RUN",SOURCE_CHECK_QUOTIENT_SOUND_RUN;
 "SOURCE_CHECK_QUOTIENT_GRADED",SOURCE_CHECK_QUOTIENT_GRADED;
 "SOURCE_CHECK_QUOTIENT_SOUND_GRADED",SOURCE_CHECK_QUOTIENT_SOUND_GRADED;
 "SOURCE_CHECK_QUOTIENT_DECLINE",SOURCE_CHECK_QUOTIENT_DECLINE;
 "SOURCE_CHECK_QUOTIENT_NON_TYPE",SOURCE_CHECK_QUOTIENT_NON_TYPE;
 "SOURCE_CHECK_QUOTIENT_TYPE",SOURCE_CHECK_QUOTIENT_TYPE;
 "SOURCE_CHECK_QUOTIENT_SOUND_PIN",SOURCE_CHECK_QUOTIENT_SOUND_PIN];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE QUOTIENT STAGE VERIFIED] %s\n%!" name) source_quotient_stage_theorems;;
