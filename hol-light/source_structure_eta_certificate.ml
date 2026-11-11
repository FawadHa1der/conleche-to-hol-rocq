(* Actual structure-eta calls derive equality using lower checked calls and
   the stored static reconstruction invariant. *)
open Con_leche;;
open Source_claims;;
open Source_context;;
open Source_io;;
open Source_quick;;
open Source_knot_shapes;;
open Source_semantic_services;;
open Source_io_normal_member;;
open Source_unit_execution;;
open Source_comparison_values;;
open Source_structure_eta_execution;;
open Source_eta_values;;
open Source_structure_eta_values;;
let SOURCE_STRUCTURE_ETA_CERTIFICATE = prove
 (`!S cval env phi mode fuel d a b. SetTheory S /\ source_etaValues S cval env /\
   source_callsSound S cval env phi(source_pureKnot mode fuel) /\
   source_structEtaCert(source_pureKnot mode fuel)env d a b=INR T ==>
   source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode fuel`;`env:kenv`;`d:num`;`a:kexpr`;`b:kexpr`]SOURCE_STRUCTURE_ETA_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tb:kexpr`(X_CHOOSE_THEN `wtb:kexpr`STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`source_pureKnot mode fuel`;`env:kenv`;`d:num`;`a:kexpr`;`b:kexpr`;`wtb:kexpr`]SOURCE_STRUCTURE_ETA_WITH_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `us:klevel list`
   (X_CHOOSE_THEN `ctor:constant_val`(X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `nf:num`
   (X_CHOOSE_THEN `tn:kname`(X_CHOOSE_THEN `vs:klevel list`(X_CHOOSE_THEN `former:constant_val`
   (X_CHOOSE_THEN `caps:ind_caps`STRIP_ASSUME_TAC))))))))) THEN
  SUBGOAL_THEN `source_ioClaim S cval env phi d b tb /\ source_redClaim S cval env phi d tb wtb` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(source_defeqClaim S cval env phi d)(rule_take(caps_etaParams caps)(getAppArgs a))(getAppArgs wtb) /\
   ALL2(source_defeqClaim S cval env phi d)(rule_drop(caps_etaParams caps)(getAppArgs a))
    (MAP(\i. EProj tn i b)(source_indices(caps_etaFields caps)))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_LIST_CALLS THEN EXISTS_TAC `source_pureKnot mode fuel` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_DEFEQ_CLAIM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
   `b:kexpr`;`tb:kexpr`;`wtb:kexpr`]SOURCE_IO_NORMAL_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_KNOT_WHNF_PI_SHAPE;SOURCE_UNIT_FORMER_NONPI];ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(MP_TAC o SPECL[`Gamma:kexpr list`;`rho:num->V`]))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
   `Gamma:kexpr list`;`rho:num->V`;`a:kexpr`;`b:kexpr`;`wtb:kexpr`;`c:kname`;`us:klevel list`;
   `ctor:constant_val`;`np:num`;`nf:num`;`tn:kname`;`vs:klevel list`;`former:constant_val`;`caps:ind_caps`]SOURCE_STRUCTURE_ETA_AT) THEN
  ASM_REWRITE_TAC[SOURCE_COMPARE_READY] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[GIOMem;SOURCE_CTX_SUB;SOURCE_LEAVES_GR_SUB]);;
let source_structure_eta_certificate_theorems = ["SOURCE_STRUCTURE_ETA_CERTIFICATE",SOURCE_STRUCTURE_ETA_CERTIFICATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE STRUCTURE ETA CERTIFICATE VERIFIED] %s\n%!" name)source_structure_eta_certificate_theorems;;
