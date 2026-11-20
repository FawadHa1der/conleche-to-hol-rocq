(* Every traced nested caller selects an installed datum and its exact
   constructor row. The root alternative remains the actual checked root
   list, which is installed only after this pass completes. *)
open Con_leche;;
open Source_nf_caller;;
open Source_grown_stored_selection;;
let SOURCE_NF_CALLER_STORED_ORIGIN = prove
 (`!S env cval blocks ctx css rootHoles prog hi us ds names holes cv nf.
   source_lfpReadingState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_ctxFind ctx=Env_find env /\
   source_nfCaller ctx css rootHoles prog hi us ds names holes cv nf ==>
   (prog=[] /\ hi=source_hiAt ctx 0 /\ us=MAP LParam(source_ctxLps ctx) /\
    ds=source_ctxParams ctx /\ names=source_ctxNames ctx /\ holes=rootHoles /\
    MEM(cv,nf)(source_flat css)) \/
   (?D name j fs. MEM D blocks /\ source_lfpFormerRecord S D env cval /\
    (!k. MEM k names <=> MEM k(source_lfpNames D)) /\ MEM name names /\
    source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
    source_lfpMember D name<source_lfpMembers D /\
    source_nthOption(source_lfpCtorNames D(source_lfpMember D name))j=SOME(cv_name cv) /\
    source_nthOption(source_lfpFields D(source_lfpMember D name))j=SOME fs /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D(source_lfpMember D name)j cv nf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nfCaller ctx css rootHoles prog hi us ds names holes cv nf` THEN
  REWRITE_TAC[SOURCE_NF_CALLER] THEN DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `outer:source_nest_hole list`(X_CHOOSE_THEN `n:kname`(X_CHOOSE_THEN `cty:kexpr`
    (X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `grp:(kname#kexpr)list`
     (X_CHOOSE_THEN `cs:(constant_val#num)list` STRIP_ASSUME_TAC))))))) THENL
   [ASM_REWRITE_TAC[];DISJ2_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_GROWN_STORED_CTOR_SELECTED THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(outer:source_nest_hole list))`;
    `us:klevel list`;`ds:kexpr list`;`n:kname`;`cty:kexpr`;`np:num`;`cs:(constant_val#num)list`] THEN
  ASM_REWRITE_TAC[]);;
let source_nf_stored_origin_theorems=["SOURCE_NF_CALLER_STORED_ORIGIN",SOURCE_NF_CALLER_STORED_ORIGIN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF STORED ORIGIN VERIFIED] %s\n%!" name)source_nf_stored_origin_theorems;;
