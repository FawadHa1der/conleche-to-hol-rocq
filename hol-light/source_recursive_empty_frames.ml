(* Empty enclosing container frames hold no occurrence.  Removing them
   preserves every actual argument list and transfers supported membership. *)
open Con_leche;;
open Source_off_domain;;
open Source_recursive_frame_shift;;
let SOURCE_EMPTY_FRAMES = new_definition
 `source_emptyFrames S n (rho:num->V)=source_consValues(REPLICATE n(st_empty S))rho`;;
let SOURCE_EMPTY_REL = new_definition
 `source_emptyRel S n (r:(num->V)->(num->V)->bool)sigma sigma' <=>
   ?rho rho'. r rho rho' /\ sigma=source_emptyFrames S n rho /\ sigma'=source_emptyFrames S n rho'`;;
let SOURCE_LOWER_OCCURRENCE = new_definition
 `source_lowerOccurrence n (occ:num#V list#V)=(FST occ-n,SND occ)`;;
let SOURCE_REPLICATE_VALUES_PUSH = prove
 (`!n a rho. source_consValues(REPLICATE n a)(vpush a rho)=
   vpush a(source_consValues(REPLICATE n a)rho)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE;SOURCE_CONS_VALUES]);;
let SOURCE_REPLICATE_VALUES_INNER = prove
 (`!n a rho i. i<n ==> source_consValues(REPLICATE n a)rho i=a`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  ASM_REWRITE_TAC[REPLICATE;SOURCE_CONS_VALUES;SOURCE_REPLICATE_VALUES_PUSH;vpush;LT_SUC]);;
let SOURCE_EMPTY_FRAMES_DROP = prove
 (`!S n rho. source_dropFrame n(source_emptyFrames S n rho)=rho`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL[`REPLICATE n(st_empty S)`;`rho:num->V`]SOURCE_DROP_FRAME_CONS) THEN
  REWRITE_TAC[LENGTH_REPLICATE;SOURCE_EMPTY_FRAMES]);;
let SOURCE_EMPTY_FRAMES_OUTER = prove
 (`!S n rho i. n<=i ==> source_emptyFrames S n rho i=rho(i-n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
  MP_TAC(SPECL[`REPLICATE n(st_empty S)`;`rho:num->V`;`d:num`]SOURCE_CONS_VALUES_OUTER) THEN
  REWRITE_TAC[LENGTH_REPLICATE;SOURCE_EMPTY_FRAMES;ADD_SUB2]);;
let SOURCE_EMPTY_OCC_ABOVE = prove
 (`!S n rho occ. SetTheory S /\ source_occHolds S(source_emptyFrames S n rho)occ ==> n<=FST occ`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OCC_HOLDS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `n<=FST(occ:num#V list#V)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_emptyFrames S n rho(FST(occ:num#V list#V))=st_empty S` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_EMPTY_FRAMES] THEN MATCH_MP_TAC SOURCE_REPLICATE_VALUES_INNER THEN ASM_REWRITE_TAC[GSYM NOT_LE];
    ASM_MESON_TAC[SOURCE_APPS_EMPTY;ST_NOT_MEM_EMPTY]]);;
let SOURCE_EMPTY_OCC_LOWER = prove
 (`!S n rho occ. n<=FST(occ:num#V list#V) ==>
   (source_occHolds S(source_emptyFrames S n rho)occ <=> source_occHolds S rho(source_lowerOccurrence n occ))`,
  SIMP_TAC[SOURCE_OCC_HOLDS;SOURCE_LOWER_OCCURRENCE;SOURCE_EMPTY_FRAMES_OUTER;FST;SND]);;
let SOURCE_EMPTY_REL_PAIR = prove
 (`!S n r rho rho'. r rho rho' ==>
   source_emptyRel S n r(source_emptyFrames S n rho)(source_emptyFrames S n rho')`,
  REWRITE_TAC[SOURCE_EMPTY_REL] THEN MESON_TAC[]);;
let SOURCE_EMPTY_PT_FREE = prove
 (`!S n q q' r. SetTheory S /\ source_occPtFree S q r /\
   (!i arity. n<=i /\ q' i arity ==> q(i-n)arity) ==>
   source_occPtFree S q'(source_emptyRel S n r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_OCC_PT_FREE;SOURCE_EMPTY_REL] THEN
  MAP_EVERY X_GEN_TAC[`s:num->V`;`s0:num->V`] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho0:num->V` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`vs:V list`] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `n<=i` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`n:num`;`rho:num->V`;`(i:num,vs:V list,st_pt S)`] SOURCE_EMPTY_OCC_ABOVE) THEN
    ASM_REWRITE_TAC[SOURCE_OCC_HOLDS;FST;SND];ALL_TAC] THEN
  UNDISCH_TAC `source_occPtFree S q r` THEN REWRITE_TAC[SOURCE_OCC_PT_FREE] THEN
  DISCH_THEN(MP_TAC o SPECL[`rho:num->V`;`rho0:num->V`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL[`i-n:num`;`vs:V list`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];ASM_MESON_TAC[SOURCE_EMPTY_FRAMES_OUTER]]);;
let source_recursive_empty_frames_theorems = [
 "SOURCE_REPLICATE_VALUES_PUSH",SOURCE_REPLICATE_VALUES_PUSH;
 "SOURCE_REPLICATE_VALUES_INNER",SOURCE_REPLICATE_VALUES_INNER;
 "SOURCE_EMPTY_FRAMES_DROP",SOURCE_EMPTY_FRAMES_DROP;
 "SOURCE_EMPTY_FRAMES_OUTER",SOURCE_EMPTY_FRAMES_OUTER;
 "SOURCE_EMPTY_OCC_ABOVE",SOURCE_EMPTY_OCC_ABOVE;
 "SOURCE_EMPTY_OCC_LOWER",SOURCE_EMPTY_OCC_LOWER;
 "SOURCE_EMPTY_REL_PAIR",SOURCE_EMPTY_REL_PAIR;
 "SOURCE_EMPTY_PT_FREE",SOURCE_EMPTY_PT_FREE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE EMPTY FRAMES VERIFIED] %s\n%!" name)source_recursive_empty_frames_theorems;;
