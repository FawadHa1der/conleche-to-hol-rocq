(* Preserve structure eta laws in the actual temporary former environment.
   New formers cannot trigger an eta rule before their fresh constructors exist. *)
open Con_leche;;
open Source_former_eta_fresh;;
let SOURCE_FORMERS_CTOR_OLD = prove
 (`!cvs p isRec i env n ctor np nf.
   Env_find(source_consBlockInds p isRec cvs i env)n=SOME(CICtor ctor np nf) ==>
   ~MEM n(MAP cv_name cvs) /\ Env_find env n=SOME(CICtor ctor np nf)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~MEM(n:kname)(MAP cv_name cvs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_PRESENT;injectivity "option";distinctness "constant_info"];
    ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_OTHER]]);;
let SOURCE_FORMERS_ETA_OLD = prove
 (`!cvs p isRec i env tn former caps c ctor np nf.
   source_nameNodup(MAP cv_name cvs) /\
   (!j cv. source_nthOption cvs j=SOME cv /\ caps_eta(source_blockCapsAt p(i+j)isRec) ==>
      Env_find(source_consBlockInds p isRec cvs i env)(caps_etaCtor(source_blockCapsAt p(i+j)isRec))=NONE) /\
   Env_find(source_consBlockInds p isRec cvs i env)tn=SOME(CIIndAll former caps) /\
   Env_find(source_consBlockInds p isRec cvs i env)c=SOME(CICtor ctor np nf) /\
   caps_eta caps /\ caps_etaCtor caps=c ==>
   ~MEM tn(MAP cv_name cvs) /\ Env_find env tn=SOME(CIIndAll former caps)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~MEM(tn:kname)(MAP cv_name cvs)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?j. source_nthOption(cvs:constant_val list)j=SOME cv`(X_CHOOSE_THEN `j:num` ASSUME_TAC) THENL
     [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN UNDISCH_TAC `MEM(cv:constant_val)cvs` THEN REWRITE_TAC[MEM_EXISTS_EL] THEN MESON_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `Env_find(source_consBlockInds p isRec cvs i env)(cv_name cv)=SOME(CIIndAll cv(source_blockCapsAt p(i+j)isRec))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_FORMERS_LOOKUP_INDEX THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
    SUBGOAL_THEN `(caps:ind_caps)=source_blockCapsAt p(i+j)isRec` ASSUME_TAC THENL
     [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
    SUBGOAL_THEN `Env_find(source_consBlockInds p isRec cvs i env)c=NONE` ASSUME_TAC THENL
     [ASM_MESON_TAC[];ASM_MESON_TAC[distinctness "option"]];
    ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_OTHER]]);;
let SOURCE_FORMERS_HEAD_OLD = prove
 (`!cvs p isRec i env S w cval n phi us.
   ~MEM n(MAP cv_name cvs) ==>
   source_projectionHead S(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env)phi n us=
    source_projectionHead S cval env phi n us`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_PROJECTION_HEAD;interp] THEN
  ASM_SIMP_TAC[SOURCE_FORMERS_LOOKUP_OTHER;SOURCE_FORMER_READINGS_OTHER]);;
let SOURCE_FORMERS_ETA_VALUES = prove
 (`!cvs p isRec i env S w cval.
   source_etaValues S cval env /\ source_nameNodup(MAP cv_name cvs) /\
   (!j cv. source_nthOption cvs j=SOME cv /\ caps_eta(source_blockCapsAt p(i+j)isRec) ==>
      Env_find(source_consBlockInds p isRec cvs i env)(caps_etaCtor(source_blockCapsAt p(i+j)isRec))=NONE) ==>
   source_etaValues S(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ETA_VALUES] THEN
  MAP_EVERY X_GEN_TAC[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~MEM(tn:kname)(MAP cv_name cvs) /\ Env_find env tn=SOME(CIIndAll former caps)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FORMERS_ETA_OLD THEN MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`isRec:bool`;`i:num`;`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `~MEM(c:kname)(MAP cv_name cvs) /\ Env_find env c=SOME(CICtor ctor np nf)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FORMERS_CTOR_OLD THEN MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`isRec:bool`;`i:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_FORMERS_HEAD_OLD] THEN UNDISCH_TAC `source_etaValues S cval env` THEN REWRITE_TAC[SOURCE_ETA_VALUES] THEN
  DISCH_THEN(MP_TAC o SPECL[`tn:kname`;`former:constant_val`;`caps:ind_caps`;`c:kname`;`ctor:constant_val`;`np:num`;`nf:num`]) THEN ASM_REWRITE_TAC[]);;
let source_former_eta_install_theorems=[
 "SOURCE_FORMERS_CTOR_OLD",SOURCE_FORMERS_CTOR_OLD;
 "SOURCE_FORMERS_ETA_OLD",SOURCE_FORMERS_ETA_OLD;
 "SOURCE_FORMERS_HEAD_OLD",SOURCE_FORMERS_HEAD_OLD;
 "SOURCE_FORMERS_ETA_VALUES",SOURCE_FORMERS_ETA_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER ETA INSTALL VERIFIED] %s\n%!" name)source_former_eta_install_theorems;;
