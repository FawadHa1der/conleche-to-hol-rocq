(* Erasure is justified by the sort at the actual recorded field index.
   The non-Prop branch also covers a structure universe evaluated at zero. *)
open Con_leche;;
open Source_syntax;;
open Source_block_constructors;;
open Source_logic_values;;
open Source_projection_recorded_sorts;;
let SOURCE_RECORDED_FIELD_POINT = prove
 (`!S cval env phi r n prop large s np fvs idxArgs sorts j fv Gamma rho x.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkStructFieldSortsI r env prop large s np fvs idxArgs n=INR sorts /\ j<n /\
   source_nthOption fvs j=SOME fv /\
   source_iotaGood S cval env phi(np+j)Gamma rho(source_fvarTypeD fv) /\
   GSat S cval env Gamma phi rho /\ Level_eval phi(EL j sorts)=0 /\
   st_mem S x(interp S cval env(source_readAt(np+j)(source_fvarTypeD fv))phi rho) ==>
   x=st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`n:num`;`prop:bool`;`large:bool`;`s:klevel`;`np:num`;
    `fvs:kexpr list`;`idxArgs:kexpr list`;`sorts:klevel list`;`j:num`;`fv:kexpr`;
    `Gamma:kexpr list`;`rho:num->V`]SOURCE_RECORDED_FIELD_UNIVERSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_PROP_MEMBER_POINT THEN
  EXISTS_TAC `interp S cval env(source_readAt(np+j)(source_fvarTypeD fv))phi rho` THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_NONPROP_RECORDED_FIELD_POINT = prove
 (`!S cval env phi r n large s np fvs idxArgs sorts j fv Gamma rho x.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkStructFieldSortsI r env F large s np fvs idxArgs n=INR sorts /\ j<n /\
   source_nthOption fvs j=SOME fv /\
   source_iotaGood S cval env phi(np+j)Gamma rho(source_fvarTypeD fv) /\
   GSat S cval env Gamma phi rho /\ Level_eval phi s=0 /\
   st_mem S x(interp S cval env(source_readAt(np+j)(source_fvarTypeD fv))phi rho) ==>
   x=st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(sorts:klevel list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FIELD_SORTS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `Level_eval phi(EL j sorts)=0` ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`r:source_calls`;`env:kenv`;`large:bool`;`s:klevel`;
      `np:num`;`fvs:kexpr list`;`idxArgs:kexpr list`;`sorts:klevel list`;`phi:kname->num`]
      SOURCE_FIELD_SORTS_EVAL_BOUND) THEN
    ASM_REWRITE_TAC[GSYM ALL_EL] THEN DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[LE];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`n:num`;`F`;`large:bool`;`s:klevel`;`np:num`;
    `fvs:kexpr list`;`idxArgs:kexpr list`;`sorts:klevel list`;`j:num`;`fv:kexpr`;
    `Gamma:kexpr list`;`rho:num->V`;`x:V`]SOURCE_RECORDED_FIELD_POINT) THEN ASM_REWRITE_TAC[]);;
let source_projection_recorded_points_theorems=[
 "SOURCE_RECORDED_FIELD_POINT",SOURCE_RECORDED_FIELD_POINT;
 "SOURCE_NONPROP_RECORDED_FIELD_POINT",SOURCE_NONPROP_RECORDED_FIELD_POINT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION RECORDED POINTS VERIFIED] %s\n%!" name)source_projection_recorded_points_theorems;;
