(* A type reading retains its actual annotated source context and satisfying
   valuation. Opening and normalization therefore use the same checker
   judgments, rather than an unrestricted interpretation premise. *)
open Con_leche;;
open Source_syntax;;
open Source_context;;
open Source_claims;;
open Source_full;;
open Source_iota_fit;;
open Source_type_sort;;
open Source_type_reduction;;
let SOURCE_FRAMED_TYPE_AT = new_definition
 `source_framedTypeAt S cval env phi rho d e <=> ?Gamma.
   source_iotaGood S cval env phi d Gamma rho e /\ GSat S cval env Gamma phi rho /\
   source_gradedTy S cval env phi rho(source_readAt d e)`;;
let SOURCE_FRAMED_TYPE_AT_GRADE = prove
 (`!S cval env phi rho d e. source_framedTypeAt S cval env phi rho d e ==>
   source_frame d e /\ source_gradedTy S cval env phi rho(source_readAt d e)`,
  REWRITE_TAC[SOURCE_FRAMED_TYPE_AT;SOURCE_IOTA_GOOD] THEN MESON_TAC[]);;
let SOURCE_FRAMED_TYPE_AT_DOMAIN = prove
 (`!S cval env phi rho d A B. source_framedTypeAt S cval env phi rho d(EForall A B) ==>
   source_framedTypeAt S cval env phi rho d A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN
  DISCH_THEN(X_CHOOSE_THEN `Gamma:kexpr list` STRIP_ASSUME_TAC) THEN EXISTS_TAC `Gamma:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_GOOD_DOMAIN THEN EXISTS_TAC `B:kexpr` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_IOTA_DOMAIN_GRADED THEN EXISTS_TAC `B:kexpr` THEN ASM_MESON_TAC[SOURCE_GRADEDTY]]);;
let SOURCE_FRAMED_TYPE_AT_OPEN = prove
 (`!S cval env phi rho d A B x. source_framedTypeAt S cval env phi rho d(EForall A B) /\
   st_mem S x(interp S cval env(source_readAt d A)phi rho) ==>
   source_framedTypeAt S cval env phi(vpush x rho)(SUC d)(source_inst1(EFVar d A)0 B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `Gamma:kexpr list` STRIP_ASSUME_TAC)ASSUME_TAC) THEN
  EXISTS_TAC `CONS(source_readAt d A)Gamma` THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `Gamma:kexpr list`;`rho:num->V`;`A:kexpr`;`B:kexpr`;`x:V`] SOURCE_READER_GOOD_OPEN) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_FRAMED_TYPE_AT_RED = prove
 (`!S cval env phi rho d e out. SetTheory S /\ source_framedTypeAt S cval env phi rho d e /\
   source_redClaim S cval env phi d e out ==>
   source_framedTypeAt S cval env phi rho d out /\
   interp S cval env(source_readAt d e)phi rho=interp S cval env(source_readAt d out)phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `Gamma:kexpr list`;`rho:num->V`;`e:kexpr`;`out:kexpr`] SOURCE_READER_TYPE_RED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]);;
let source_type_context_theorems = [
 "SOURCE_FRAMED_TYPE_AT_GRADE",SOURCE_FRAMED_TYPE_AT_GRADE;
 "SOURCE_FRAMED_TYPE_AT_DOMAIN",SOURCE_FRAMED_TYPE_AT_DOMAIN;
 "SOURCE_FRAMED_TYPE_AT_OPEN",SOURCE_FRAMED_TYPE_AT_OPEN;
 "SOURCE_FRAMED_TYPE_AT_RED",SOURCE_FRAMED_TYPE_AT_RED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TYPE CONTEXT VERIFIED] %s\n%!" name)source_type_context_theorems;;
