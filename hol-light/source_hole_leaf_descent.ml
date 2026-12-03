(* A fitted actual index spine turns normalized hole-leaf membership into
   the concrete admissibility conclusion. No fit is inferred from Prop. *)
open Con_leche;;
open Source_admissible_carrier_holes;;
open Source_nat_reduction;;
open Source_hole_spines;;
let SOURCE_HOLE_LEAF_APPLICATION = prove
 (`!S cval env phi d leaf i ty candidate.
   getAppFn leaf=EFVar i ty ==>
   interp S cval env(source_readAt d leaf)phi candidate=
   spine_apps S(candidate(d-1-i))
    (MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_readAt d leaf=mkAppN(EBVar(d-1-i))(MAP(source_readAt d)(getAppArgs leaf))` SUBST1_TAC THENL
   [GEN_REWRITE_TAC(LAND_CONV o RAND_CONV)[GSYM MKAPPN_GETAPP] THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN;ADD_CLAUSES];
    REWRITE_TAC[SPINE_INTERP_APPS;interp;GSYM MAP_o;o_DEF]]);;
let SOURCE_ADMISSIBLE_HOLE_LEAF_DESCENT = prove
 (`!S cval env phi d leaf i ty candidate D levels params b m G indices y.
   getAppFn leaf=EFVar i ty /\
   source_lfpHoleAdmissible S D levels params b m G(candidate(d-1-i)) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels params(source_lfpIndices D m)indices /\
   indices=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf) /\
   st_mem S y(interp S cval env(source_readAt d leaf)phi candidate) ==>
   G b m(source_tupW S(source_lfpIndexLevel D levels m)indices)y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(indices:V list)=LENGTH(source_lfpIndices D m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S y(spine_apps S(candidate(d-1-i))indices)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
     `leaf:kexpr`;`i:num`;`ty:kexpr`;`candidate:num->V`]SOURCE_HOLE_LEAF_APPLICATION) THEN ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpHoleAdmissible S D levels params b m G(candidate(d-1-i))` THEN
  REWRITE_TAC[SOURCE_LFP_HOLE_ADMISSIBLE] THEN
  DISCH_THEN(MP_TAC o SPECL[`indices:V list`;`y:V`]) THEN ASM_REWRITE_TAC[]);;
let source_hole_leaf_descent_theorems=[
 "SOURCE_HOLE_LEAF_APPLICATION",SOURCE_HOLE_LEAF_APPLICATION;
 "SOURCE_ADMISSIBLE_HOLE_LEAF_DESCENT",SOURCE_ADMISSIBLE_HOLE_LEAF_DESCENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HOLE LEAF DESCENT VERIFIED] %s\n%!" name)source_hole_leaf_descent_theorems;;
