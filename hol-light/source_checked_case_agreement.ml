(* Actual nonindexed large-Prop checking supplies unique normalized
   payloads and hence computation of the concrete erased case value. *)
open Con_leche;;
open Source_normal_spine_equivalence;;
open Source_large_prop_fields;;
open Source_single_case_agreement;;
let SOURCE_CHECKED_NORMAL_PAYLOAD_UNIQUE = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' fvs tail rho s us.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_openPisAtFvars n cur(base+j)=SOME(fvs,tail) /\
   source_checkStructFieldSortsI r env T T s(base+j)fvs[]n=INR us ==>
   !xs ys. source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs /\
    source_spineFit S cval env phi rho(source_readFields(base+j)nds)ys ==> xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_proofFields S cval env phi rho(source_readFields(base+j)(MAP source_fvarTypeD fvs))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_NONINDEXED_PROOF_FIELDS THEN
    MAP_EVERY EXISTS_TAC[`n:num`;`r:source_calls`;`cur:kexpr`;`tail:kexpr`;`s:klevel`;`us:klevel list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`fvs:kexpr list`;`tail:kexpr`;`rho:num->V`]
    SOURCE_NORMAL_SPINE_EQUIVALENCE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC[`xs:V list`;`ys:V list`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_PROOF_FIELDS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC[`source_readFields(base+j)(MAP source_fvarTypeD fvs)`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_CHECKED_NORMAL_CASE_AGREEMENT = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' fvs tail rho s us iw ess idx branch.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_openPisAtFvars n cur(base+j)=SOME(fvs,tail) /\
   source_checkStructFieldSortsI r env T T s(base+j)fvs[]n=INR us ==>
   !x y. source_caseOutput S cval env phi iw rho[source_readFields(base+j)nds]ess idx branch x /\
     source_caseOutput S cval env phi iw rho[source_readFields(base+j)nds]ess idx branch y ==> x=y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_SINGLE_CASE_OUTPUT_UNIQUE THEN
  MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`fvs:kexpr list`;`tail:kexpr`;`rho:num->V`;
    `s:klevel`;`us:klevel list`]SOURCE_CHECKED_NORMAL_PAYLOAD_UNIQUE) THEN ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_NORMAL_ERASED_IOTA = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' fvs tail rho s us iw ess idx branch xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_openPisAtFvars n cur(base+j)=SOME(fvs,tail) /\
   source_checkStructFieldSortsI r env T T s(base+j)fvs[]n=INR us /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs /\
   source_indexValue S cval env phi iw(source_consValues xs rho)(source_getDefault ess 0[])=idx ==>
   source_erasedCaseValue S cval env phi iw rho[source_readFields(base+j)nds]ess idx branch=
    spine_apps S(branch 0)xs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ERASED_CASE_UNIQUE THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_SINGLE_CASE_OUTPUT] THEN EXISTS_TAC `xs:V list` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`fvs:kexpr list`;`tail:kexpr`;`rho:num->V`;
    `s:klevel`;`us:klevel list`;`iw:num`;`ess:(kexpr list)list`;`idx:V`;`branch:num->V`]SOURCE_CHECKED_NORMAL_CASE_AGREEMENT) THEN
  ASM_REWRITE_TAC[]);;
let source_checked_case_agreement_theorems=[
 "SOURCE_CHECKED_NORMAL_PAYLOAD_UNIQUE",SOURCE_CHECKED_NORMAL_PAYLOAD_UNIQUE;
 "SOURCE_CHECKED_NORMAL_CASE_AGREEMENT",SOURCE_CHECKED_NORMAL_CASE_AGREEMENT;
 "SOURCE_CHECKED_NORMAL_ERASED_IOTA",SOURCE_CHECKED_NORMAL_ERASED_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CHECKED CASE AGREEMENT VERIFIED] %s\n%!" name)source_checked_case_agreement_theorems;;
