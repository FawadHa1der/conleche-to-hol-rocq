(* Hole-independent original domains give a complete closed constructor
   telescope after the actual positivity loop; output-kind assumptions are
   unnecessary. The checked return guard supplies index independence. *)
open Con_leche;;
open Source_field_gaps;;
let SOURCE_DOMAIN_GAPS_FIELDS_CLOSED = prove
 (`!n ctx r env fuel prog base j cur st ks nds body st' lo hi.
   source_callsShift env r /\ source_callsFrames env r /\ source_frame(base+j)cur /\ hi<=base+j /\
   (!p. lo<=p /\ p<hi ==> source_piDomainsGap p cur) /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   source_teleNoHoles(source_closedHoles(base+j)lo hi)(source_readFields(base+j)nds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_whnfFrames r env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRUCTURAL_WHNF_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `!p. lo<=p /\ p<hi ==> ALL(source_depthGap p)nds` ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;`prog:source_nest_hole list`;
      `base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;
      `body:kexpr`;`st':source_nest_state`;`p:num`]SOURCE_NEST_FIELDS_GAPS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[LTE_TRANS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_READ_FIELDS_NO_HOLES THEN EXISTS_TAC `[]:kname list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FIELD_FRAMES_NO_HOLES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_FRAMES];
    REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_GAPS_NO_OCCURRENCE THEN ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_DOMAIN_GAPS_CTOR_CLOSED = prove
 (`!n ctx r env fuel prog base j cur st ks nds body st' names lo hi.
   source_callsShift env r /\ source_callsFrames env r /\ source_frame(base+j)cur /\ hi<=base+j /\
   (!p. lo<=p /\ p<hi ==> source_piDomainsGap p cur) /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   ALL(\a. ~source_nestOcc names lo hi a)(getAppArgs body) ==>
   source_teleNoHoles(source_closedHoles(base+j)lo hi)(source_readFields(base+j)nds) /\
   ALL(source_noHoles(source_afterHoles(source_closedHoles(base+j)lo hi)(source_readFields(base+j)nds)))
    (MAP(source_readAt(base+j+n))(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_DOMAIN_GAPS_FIELDS_CLOSED];ALL_TAC] THEN
  SUBGOAL_THEN `source_whnfFrames r env` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STRUCTURAL_WHNF_FRAMES];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=n /\ source_frame(base+j+n)body` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH;SOURCE_NEST_FIELDS_FRAMES];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_AFTER_CLOSED_HOLES;SOURCE_READ_FIELDS_LENGTH] THEN
  MP_TAC(SPECL[`base+j+n`;`names:kname list`;`lo:num`;`hi:num`;`body:kexpr`]SOURCE_FRAMED_RETURN_CLOSED) THEN
  ASM_REWRITE_TAC[ADD_ASSOC]);;
let source_nonrecursive_telescope_theorems=[
 "SOURCE_DOMAIN_GAPS_FIELDS_CLOSED",SOURCE_DOMAIN_GAPS_FIELDS_CLOSED;
 "SOURCE_DOMAIN_GAPS_CTOR_CLOSED",SOURCE_DOMAIN_GAPS_CTOR_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NONRECURSIVE TELESCOPE VERIFIED] %s\n%!" name)source_nonrecursive_telescope_theorems;;
