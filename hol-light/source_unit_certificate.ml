(* Actual source unitlike comparison consumes static subsingleton former laws.
   Pi rigidity is proved for the very pure-knot calls executed by the checker. *)
open Con_leche;;
open Io_grade;;
open Source_claims;;
open Source_context;;
open Source_io;;
open Source_defeq;;
open Source_knot_shapes;;
open Source_semantic_services;;
open Source_io_normal_member;;
open Source_unit_execution;;
open Source_unit_types;;
let SOURCE_UNIT_CERTIFICATE = prove
 (`!S cval env phi mode fuel d a b. SetTheory S /\ source_unitTypes S cval env /\
   source_callsSound S cval env phi(source_pureKnot mode fuel) /\
   source_structUnitCert(source_pureKnot mode fuel)env d a b=INR T ==>
   source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode fuel`;`env:kenv`;`d:num`;`a:kexpr`;`b:kexpr`]SOURCE_UNIT_RUN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ta:kexpr`(X_CHOOSE_THEN `wta:kexpr`(X_CHOOSE_THEN `tb:kexpr`(X_CHOOSE_THEN `wtb:kexpr`
   (X_CHOOSE_THEN `tn:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` STRIP_ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `source_ioClaim S cval env phi d a ta /\ source_redClaim S cval env phi d ta wta /\
   source_ioClaim S cval env phi d b tb /\ source_redClaim S cval env phi d tb wtb /\
   source_defeqClaim S cval env phi d wta wtb` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_DEFEQ_CLAIM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
   `a:kexpr`;`ta:kexpr`;`wta:kexpr`]SOURCE_IO_NORMAL_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_KNOT_WHNF_PI_SHAPE;SOURCE_UNIT_FORMER_NONPI];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(MP_TAC o SPECL[`Gamma:kexpr list`;`rho:num->V`]))) THEN
  ASM_REWRITE_TAC[GIOMem] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
   `b:kexpr`;`tb:kexpr`;`wtb:kexpr`]SOURCE_IO_NORMAL_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_KNOT_WHNF_PI_SHAPE];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(MP_TAC o SPECL[`Gamma:kexpr list`;`rho:num->V`]))) THEN
  ASM_REWRITE_TAC[GIOMem] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d wta)phi rho=interp S cval env(source_readAt d wtb)phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_CTX_SUB;SOURCE_LEAVES_GR_SUB;ST_ISTY_NE_PT];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
   `wta:kexpr`;`tn:kname`;`us:klevel list`;`cv:constant_val`;`caps:ind_caps`;`rho:num->V`;
   `interp S cval env(source_readAt d a)phi rho`;`interp S cval env(source_readAt d b)phi rho`]SOURCE_UNIT_TYPE_MEMBERS) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_unit_certificate_theorems = ["SOURCE_UNIT_CERTIFICATE",SOURCE_UNIT_CERTIFICATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE UNIT CERTIFICATE VERIFIED] %s\n%!" name)source_unit_certificate_theorems;;
