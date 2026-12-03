(* The actual checked constructor stage discharges temporary eta freshness.
   The resulting law applies to the concrete accepted former readings. *)
open Con_leche;;
open Source_accepted_former_model;;
open Source_block_formers;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_former_eta_fresh;;
open Source_former_results;;
open Source_former_eta_install;;
open Source_former_eta_available;;
let SOURCE_ACCEPTED_FORMERS_ETA_AVAILABLE = prove
 (`!S cval env r p isRec out cvs p1 cr q ctx iws fields results.
   source_etaAvailableValues S cval env /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR q ==>
   source_etaAvailableValues S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP cv_name cvs=source_memberNames p1 /\ source_nameNodup(MAP cv_name cvs)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_bs_members p1)=LENGTH(cvs:constant_val list)` ASSUME_TAC THENL
   [UNDISCH_TAC `MAP cv_name cvs=source_memberNames p1` THEN REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES] THEN MESON_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `!j cv. source_nthOption(cvs:constant_val list)j=SOME cv /\ caps_eta(source_blockCapsAt p1 j isRec) ==>
    Env_find out(caps_etaCtor(source_blockCapsAt p1 j isRec))=NONE` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CHECKED_ETA_CTOR_ABSENT THEN
    MAP_EVERY EXISTS_TAC[`cr:source_calls`;`out:kenv`;`cvs:constant_val list`;
      `q:((constant_val#num)list)list#((klevel list)list)list`] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `source_nthOption(cvs:constant_val list)j=SOME cv` THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[LENGTH_MAP];ALL_TAC] THEN
  SUBGOAL_THEN `out=source_consBlockInds p1 isRec cvs 0 env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  ONCE_REWRITE_TAC[ASSUME `out=source_consBlockInds p1 isRec cvs 0 env`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `out=source_consBlockInds p1 isRec cvs 0 env`]) THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`p1:source_block_shape`;`isRec:bool`;`0`;`env:kenv`;`S:st_ops`;
    `\j cv. source_namedFormer S cval env ctx cv iws fields results j`;`cval:kname->(kname->num)->V`]SOURCE_FORMERS_ETA_AVAILABLE) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;SOURCE_ACCEPTED_FORMER_READINGS]);;
let source_accepted_former_available_theorems=["SOURCE_ACCEPTED_FORMERS_ETA_AVAILABLE",SOURCE_ACCEPTED_FORMERS_ETA_AVAILABLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED FORMER AVAILABLE VERIFIED] %s\n%!" name)source_accepted_former_available_theorems;;
