(* The indexed large-Prop criterion applies to the exact normalized fields
   returned by the checker. Equality of the actual result-index readings
   recovers the fitting payload, including non-proof index fields. *)
open Con_leche;;
open Source_opened_field_recovery;;
open Source_normal_spine_equivalence;;
let SOURCE_CHECKED_INDEXED_PAYLOAD_UNIQUE = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' fvs tail rho isProp s us idxs xs ys.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_openPisAtFvars n cur(base+j)=SOME(fvs,tail) /\
   source_checkStructFieldSortsI r env isProp T s(base+j)fvs idxs n=INR us /\ Level_eval phi s=0 /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs /\
   source_spineFit S cval env phi rho(source_readFields(base+j)nds)ys /\
   MAP(\a. interp S cval env(source_readAt(base+j+n)a)phi(source_consValues xs rho))idxs=
   MAP(\a. interp S cval env(source_readAt(base+j+n)a)phi(source_consValues ys rho))idxs ==>
   xs=ys`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`cur:kexpr`;`base+j`;`fvs:kexpr list`;`tail:kexpr`]SOURCE_OPEN_PIS_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`;`fvs:kexpr list`;`tail:kexpr`;`rho:num->V`]
    SOURCE_NORMAL_SPINE_EQUIVALENCE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fieldRecoveryChecked r env phi(base+j)fvs idxs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_ZERO_FIELD_RECOVERY THEN MAP_EVERY EXISTS_TAC[`isProp:bool`;`s:klevel`;`us:klevel list`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `cur:kexpr`;`base+j`;`fvs:kexpr list`;`tail:kexpr`;`idxs:kexpr list`;`rho:num->V`;`xs:V list`;`ys:V list`]
    SOURCE_OPENED_FIELD_RECOVERY) THEN
  ANTS_TAC THENL [RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN ASM_MESON_TAC[];MESON_TAC[]]);;
let source_checked_indexed_payload_theorems=["SOURCE_CHECKED_INDEXED_PAYLOAD_UNIQUE",SOURCE_CHECKED_INDEXED_PAYLOAD_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED INDEXED PAYLOAD VERIFIED] %s\n%!" name)source_checked_indexed_payload_theorems;;
