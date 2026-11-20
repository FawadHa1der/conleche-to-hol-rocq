(* The stored, restored normalized telescope has exactly the normalized
   field spine in its computed readback frame. No Pi-value inversion is used. *)
open Con_leche;;
open Source_nest_readback;;
open Source_partial_spine;;
open Source_ctor_telescope_counts;;
open Source_telescope_read;;
let SOURCE_NF_SPINE_READBACK = prove
 (`!S cval env phi ctx prog hi dt target us ds cv nds body xs.
   source_nestStackClosed prog /\ ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   source_rawFieldFrames hi nds /\ source_frame(hi+LENGTH nds)body ==>
   (source_spineFit S cval env phi target
     (source_readCtorFields dt(LENGTH nds)(source_nfType(source_nestCtorNf ctx prog hi us ds cv nds body)))xs <=>
    source_spineFit S cval env phi(source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target)
     (source_readFields hi nds)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame hi(source_closeTelescope nds hi body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_closeTelescope nds hi body)<=hi /\
    source_bvarBound(source_closeTelescope nds hi body)=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  MP_TAC(SPECL[`nds:kexpr list`;`hi:num`;`body:kexpr`]SOURCE_CLOSE_TELESCOPE_PARTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_readCtorFields hi(LENGTH nds)(source_closeTelescope nds hi body)=source_readFields hi nds` ASSUME_TAC THENL
   [MP_TAC(SPECL[`hi:num`;`LENGTH(nds:kexpr list)`;`source_closeTelescope nds hi body`;
     `source_readFields hi nds`;`source_readAt(hi+LENGTH(nds:kexpr list))body`]SOURCE_READ_CTOR_EXACT) THEN
    ASM_SIMP_TAC[SOURCE_READ_FIELDS_LENGTH;SOURCE_READ_CLOSE_TELESCOPE] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NEST_CTOR_NF;SOURCE_NFTYPE] THEN
  MP_TAC(SPECL[`source_closeTelescope nds hi body`;`LENGTH(nds:kexpr list)`;`fs:kexpr list`;`rest:kexpr`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_nestHoleImg ctx prog`;
    `hi:num`;`dt:num`;`source_readbackFrame S cval env phi(source_nestHoleImg ctx prog)hi dt target`;
    `target:num->V`;`xs:V list`]SOURCE_PARTIAL_REPLACEMENT_CTOR_SPINE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_READBACK_IMAGES THEN ASM_REWRITE_TAC[];REWRITE_TAC[]]);;
let source_nf_spine_readback_theorems=["SOURCE_NF_SPINE_READBACK",SOURCE_NF_SPINE_READBACK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF SPINE READBACK VERIFIED] %s\n%!" name)source_nf_spine_readback_theorems;;
