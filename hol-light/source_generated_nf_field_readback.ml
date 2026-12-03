(* The K53 field selected at the generator's fresh opening is exactly the
   corresponding normalized field, read in the computed hole frame. *)
open Con_leche;;
open Source_nf_field_readback;;
open Source_generated_domain_reading;;
open Source_variable_context;;
let SOURCE_GENERATED_NF_FIELD_READBACK = prove
 (`!S cval env phi ctx prog hi dt target us ds cv nds body generated fvs result es i nd field xs.
   source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   source_rawFieldFrames hi nds /\ source_frame(hi+LENGTH nds)body /\
   source_openPisAtFvars(LENGTH nds)generated dt=SOME(fvs,result) /\
   source_targetPiDomsWith fvs(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))=SOME es /\
   source_fvarRange(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))<=dt /\
   source_bvarBound(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))=0 /\
   source_nthOption nds i=SOME nd /\ source_nthOption es i=SOME field /\ LENGTH xs=i ==>
   interp S cval env(source_readAt(dt+i)field)phi(source_consValues xs target)=
   interp S cval env(source_readAt(hi+i)nd)phi(source_consValues xs
     (source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readCtorFields dt(LENGTH nds)(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body))=
    source_readFields dt es` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GENERATED_DOMAINS_CTOR_FIELDS THEN
    MAP_EVERY EXISTS_TAC[`generated:kexpr`;`fvs:kexpr list`;`result:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `EL i(source_readFields dt es)=source_readAt(dt+i)field` ASSUME_TAC THENL
   [MP_TAC(SPECL[`es:kexpr list`;`dt:num`;`i:num`;`field:kexpr`]SOURCE_READ_FIELDS_NTH) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;
    `prog:source_nest_hole list`;`hi:num`;`dt:num`;`target:num->V`;`us:klevel list`;`ds:kexpr list`;`cv:constant_val`;
    `nds:kexpr list`;`body:kexpr`;`i:num`;`nd:kexpr`;`xs:V list`]SOURCE_NF_FIELD_READBACK) THEN ASM_REWRITE_TAC[]);;
let source_generated_nf_field_readback_theorems=["SOURCE_GENERATED_NF_FIELD_READBACK",SOURCE_GENERATED_NF_FIELD_READBACK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED NF FIELD READBACK VERIFIED] %s\n%!" name)source_generated_nf_field_readback_theorems;;
