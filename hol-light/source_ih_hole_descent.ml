(* Actual generated IH indices, K53 opening, and restored hole provenance
   combine with candidate leaf membership to give its admissible descent. *)
open Con_leche;;
open Source_ih_restored_indices;;
open Source_leaf_index_reading;;
open Source_hole_leaf_descent;;
let SOURCE_IH_HOLE_DESCENT = prove
 (`!S cval env phi depth target g t k walked od ys indices tele rawLeaf params name us rawName rawLevels field actual
    f leaf d rho candidate names lo hi i ty holeName holeLevels saved D levels frame b m G y.
   source_ihParts g t k walked od=SOME(ys,indices) /\
   source_stripPis k walked=SOME(tele,rawLeaf) /\ getAppFn rawLeaf=EConst rawName rawLevels /\
   ALL(\e. source_bvarBound e=0)params /\
   source_eraseFVarTys field=source_eraseFVarTys(source_mkPis tele
    (mkAppN(EConst name us)(APPEND params
     (source_drop(source_majorNumParams(source_getDefault(source_genClasses g)t source_defaultMajor))(getAppArgs rawLeaf))))) /\
   source_instPisWith ys field=SOME actual /\
   source_eraseFVarTys actual=source_eraseFVarTys(source_replaceFVars f leaf) /\
   source_partialImages S cval env phi f d depth rho target /\
   source_agreeOff(source_closedHoles d lo hi)rho candidate /\
   source_fvarRange leaf<=d /\ source_bvarBound leaf=0 /\
   getAppFn leaf=EFVar i ty /\ f i=SOME(mkAppN(EConst holeName holeLevels)saved) /\ LENGTH saved=LENGTH params /\
   ALL(\e. ~source_nestOcc names lo hi e)(getAppArgs leaf) /\
   source_lfpHoleAdmissible S D levels frame b m G(candidate(d-1-i)) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)levels frame(source_lfpIndices D m)
    (MAP(\a. interp S cval env(source_readAt depth a)phi target)indices) /\
   st_mem S y(interp S cval env(source_readAt d leaf)phi candidate) ==>
   G b m(source_tupW S(source_lfpIndexLevel D levels m)
    (MAP(\a. interp S cval env(source_readAt depth a)phi target)indices))y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP(\a. interp S cval env(source_readAt depth a)phi target)indices=
    MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf)` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `MAP(\a. interp S cval env(source_readAt depth a)phi target)
       (source_drop(LENGTH(params:kexpr list))(getAppArgs(source_replaceFVars f leaf)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_IH_RESTORED_INDEX_VALUES THEN
      MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`t:num`;`k:num`;`walked:kexpr`;`od:num`;`ys:kexpr list`;
       `tele:kexpr list`;`rawLeaf:kexpr`;`name:kname`;`us:klevel list`;`rawName:kname`;`rawLevels:klevel list`;
       `field:kexpr`;`actual:kexpr`] THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`f:num->kexpr option`;
       `d:num`;`depth:num`;`rho:num->V`;`target:num->V`;`candidate:num->V`;`names:kname list`;`lo:num`;`hi:num`;
       `leaf:kexpr`;`i:num`;`ty:kexpr`;`holeName:kname`;`holeLevels:klevel list`;`saved:kexpr list`]
        SOURCE_RESTORED_HOLE_INDEX_READING) THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`leaf:kexpr`;`i:num`;`ty:kexpr`;
   `candidate:num->V`;`D:source_lfp_datum`;`levels:kname->num`;`frame:num->V`;`b:num`;`m:num`;`G:num->num->V->V->bool`;
   `MAP(\a. interp S cval env(source_readAt depth a)phi target)indices`;`y:V`]SOURCE_ADMISSIBLE_HOLE_LEAF_DESCENT) THEN
  ASM_REWRITE_TAC[]);;
let source_ih_hole_descent_theorems=["SOURCE_IH_HOLE_DESCENT",SOURCE_IH_HOLE_DESCENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE IH HOLE DESCENT VERIFIED] %s\n%!" name)source_ih_hole_descent_theorems;;
